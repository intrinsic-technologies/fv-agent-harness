import Kernel.Proofs.FlowCertAssemblyPeerFrame
import Kernel.Proofs.ScheduleRunRoundEntry
import Kernel.Proofs.SysTransitionPark
import Kernel.Proofs.SysTransitionInvalidPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

open SlotModel.SysTransition (AnswerWords RetryWords CanResume FastSelection procWord
  badExitCost BadStart savedFrameInside)
open SlotModel.Schedule (modeAddr stateWord ParkedBytes HeldBytes)
open ProcessRun (fieldAddr lm)
variable {m d : Ram} {v : Fin 16} {ip sp ret : Addr}

structure PeerReply (m : Ram) (v : Fin 16) : Prop where
  mode : memLoad m (modeAddr v) 32 = 0
  words : ∃ origin result, AnswerWords v origin result m

def RetryNumber (n : Addr) : Prop := n ∈ ([0,1,2,3,24,30] : List Addr)

structure ParkedRetry (v : Fin 16) (old : PlatformState) (m : Ram) : Prop
    extends RetryWords v old m where
  eligible : RetryNumber (regRax old.cpu)

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkedRetry.frame {old : PlatformState} (r : ParkedRetry v old m)
    (fr : Frame (SlotModel.SysTransition.SavedFrame v) m d) : ParkedRetry v old d :=
  ⟨r.toRetryWords.frame fr,r.eligible⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkedRetry.number {old : PlatformState} (r : ParkedRetry v old m) :
    RetryNumber (procWord v m 14) := by
  rw [r.ax]
  exact r.eligible

inductive PeerStatus (m : Ram) (v : Fin 16) : Prop where
  | fresh {ip sp : Addr} : stateWord m v = 1 → RoleLoader.Context m v ip sp →
      ip.toNat < 2^47 → sp.toNat < 2^47 → PeerStatus m v
  | saved : stateWord m v = 1 → PeerReply m v → PeerStatus m v
  | blocked {old : PlatformState} : stateWord m v = 2 → PeerReply m v → ParkedRetry v old m →
      PeerStatus m v

omit [Kernel.Proofs.NetworkConfig] in
theorem PeerReply.selectors (r : PeerReply m v) :
    procWord v m 18 = 0x2b ∧ procWord v m 21 = 0x23 := by
  obtain ⟨_,_,words⟩ := r.words
  exact ⟨(words 18 (by decide)).read,(words 21 (by decide)).read⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem PeerReply.check (r : PeerReply m v) :
    CanResume v m ∨ (2^47 ≤ (procWord v m 17).toNat ∧ ¬ CanResume v m) := by
  rcases Nat.lt_or_ge (procWord v m 17).toNat (2^47) with low | high
  · exact .inl ⟨r.selectors.1,r.selectors.2,low⟩
  · exact .inr ⟨high,fun ok => Nat.not_lt.mpr high ok.2.2⟩

theorem PeerReply.restore (r : PeerReply x.cpu.external v)
    (env : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e v x)
    (cur : ramReadU32 x.cpu.external lm.currentSlotAddr = v.val.toUInt32)
    (a : FastSelection v ret (view x)) :
    CanResume v x.cpu.external ∨
    (2^47 ≤ (procWord v x.cpu.external 17).toNat ∧
      Resume.PlanCost e sig (SlotModel.KernelChecked w e sig) (badExitCost v x.cpu.external) k x
        (fun _ y => SlotModel.Selected w e v y ∧ SlotModel.Kept x y ∧ SlotModel.DataKept x y ∧
          BadStart v (view x) (view y))) := by
  rcases r.check with ok | ⟨high,bad⟩
  · exact .inl ok
  · exact .inr ⟨high,a.invalidPlan env sel cur bad⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem PeerFrame.mode (f : PeerFrame v m d) :
    memLoad d (modeAddr v) 32 = memLoad m (modeAddr v) 32 :=
  (f.held.mono (Q := ParkedBytes v) fun _ hp => HeldBytes.ofParked hp).load
    (n := 32) (ParkedBytes.mode v)

omit [Kernel.Proofs.NetworkConfig] in
theorem PeerFrame.context (f : PeerFrame v m d)
    (ctx : RoleLoader.Context m v ip sp) : RoleLoader.Context d v ip sp := by
  have words := SlotModel.Schedule.held_words f.held
  refine ⟨⟨?_,(f.control 728 (.inl rfl)).trans ctx.root,
    (f.control 736 (.inr rfl)).trans ctx.fs⟩,?_,f.mode.trans ctx.mode⟩
  · intro j hj
    exact (words.load (n := 64) ((savedFrameInside v).sub (8*j) 8 (by omega))).trans (ctx.words j hj)
  · intro j hj
    refine (f.image _ ?_).trans (ctx.fx j hj)
    change Kernel.Proofs.Direct.Window (RoleLoader.proc v).toNat 512
      (RoleLoader.proc v + BitVec.ofNat 64 j)
    have := RoleLoader.proc_nat v
    unfold Kernel.Proofs.Direct.Window
    rw [addr_sum _ _ (by omega)]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PeerReply.frame (r : PeerReply m v) (h : Frame (HeldBytes v) m d) :
    PeerReply d v := by
  obtain ⟨origin,result,words⟩ := r.words
  have mode := (h.mono (Q := ParkedBytes v) fun _ hp => HeldBytes.ofParked hp).load
    (n := 32) (ParkedBytes.mode v)
  exact ⟨mode.trans r.mode,origin,result,SlotModel.Schedule.held_answer h words⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem PeerStatus.frame (r : PeerStatus m v) (f : PeerFrame v m d) :
    PeerStatus d v := by
  cases r with
  | fresh live ctx lo hi => exact .fresh (f.state.trans live) (f.context ctx) lo hi
  | saved live words => exact .saved (f.state.trans live) (words.frame f.held)
  | blocked wait words retry =>
    exact .blocked (f.state.trans wait) (words.frame f.held)
      (retry.frame (SlotModel.Schedule.held_words f.held))

end Kernel.Proofs.Direct.Assembly.Slice
