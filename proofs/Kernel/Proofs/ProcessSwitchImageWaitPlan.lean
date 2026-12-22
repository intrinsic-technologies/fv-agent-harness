import Kernel.Proofs.ProcessSwitchImageWaitReads
import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessSwitchFault
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.VisitFstatQueueFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.WaitImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (stateWord owner)
open SlotModel.SysTransition (PollTickX procWord slotWord)
open SlotModel.Borrow.Poll (pollJ)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {j k n : Nat} {P : Check} {R : Resume.Post}

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun k x y o =>
  x.cpu.CPL = 0 ∧ (Frame Registry.fileBytes x.cpu.external y.cpu.external ∨
    NetRun.DenialVisit.OrdinaryCall w e sig k x y o ∨
    (∃ C, RunGuardCold.Fresh.VisitWait.BodyTick w e sig b C i k x y o) ∨
    PollTickX w e sig b (pollJ i) k x y o)

def Finish (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) : Resume.Post := fun l d =>
  Approach w e sig b l d ∧ Peers i (traceWith e sig b j) d ∧
    (∀ v, v ≠ i → owner d.cpu.external ≠ slotWord (some v)) ∧
    (stateWord d.cpu.external i = 1 ∨
      procWord i d.cpu.external 14 = regRax (traceWith e sig b j).cpu)

def Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (k : Nat) (a : PlatformState) : Prop :=
  ∃ m, Resume.PlanCost e sig (Tick w e sig b i) m k a (Finish w e sig b j i)

theorem extend (path : Resume.PlanCost e sig P n k a R)
    (step : ∀ {t x y o}, P t x y o → Tick w e sig b i t x y o)
    (rest : ∀ {l c}, Span e sig P k a l c → k + n ≤ l → R l c → Plan w e sig b j i l c) :
    Plan w e sig b j i k a := by
  have start := path.history.map (Q := Tick w e sig b i) fun _ _ _ _ _ hit => step hit
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable start (S := Finish w e sig b j i)
    fun out => rest out.1 out.2.1 out.2.2
  exact ⟨n+m,plan⟩

theorem park (p : RunGuardCold.Blocked.Ready w e sig b i j k c)
    (peers : Peers i (traceWith e sig b j) c) : Plan w e sig b j i k c := by
  have run : memLoad c.cpu.external (SlotModel.SysTransition.stateCell i) 32 = 1 := by
    rw [SlotModel.SysTransition.state_field]
    exact p.runnable
  have nr : memLoad c.cpu.external (SlotModel.SysTransition.raxCell i) 64 ≠ 6 := by
    rw [SlotModel.SysTransition.rax_field]
    change procWord i c.cpu.external 14 ≠ 6
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  have path := RunGuardCold.Fresh.VisitWrite.blockPlan (sig := sig) (l := k)
    p.boot.2.1 p.selected p.reply p.ret run p.block nr
  refine ⟨16,(path.history.map (Q := Tick w e sig b i) fun _ _ _ _ _ hit =>
    ⟨hit.raw.kernel.priv.1,.inl hit.raw.files⟩).weaken ?_⟩
  rintro l d ⟨span,_,sel,kept,data,store⟩
  have raw := span.map (Q := RunGuardCold.Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx := raw.fold (fun _ z => z.cpu.MXCSR = c.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  have parked := RunGuardCold.Blocked.scanBlocked p.waitingScan raw sel kept data mx store
    p.runnable p.saved p.retry
  have tail := Frames.block p.selected.ready sel.ready raw store
  have fx := RunGuardCold.ParkWake.fx (RunGuardCold.Blocked.blockOutside store.stored)
  exact ⟨approachParked parked,peers.trans (ofFrames tail fx),
    fun _ ne => parkedOwner parked ne,.inr (p.retry.frame (store.savedFrame i)).ax⟩

theorem answer (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (peers : Peers i (traceWith e sig b j) c)
    (rep : SlotModel.SysTransition.Reply i (view c))
    (top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2)
    (run : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (rd : SlotModel.Ready w e c) (kc : SlotModel.KernelState c)
    (finish : ∀ {l d}, RunGuardCold.Fresh.VisitWait.ReplyPost w e sig i k c l d →
      Assembly.Slice.AnswerStop w e sig b j i l d) : Plan w e sig b j i k c := by
  have tail := RunGuardCold.Fresh.VisitWrite.replyPlan (sig := sig) (l := k)
    he rep top run value rd kc
  refine ⟨14,(tail.map (Q := Tick w e sig b i) fun _ _ _ _ _ hit =>
    ⟨hit.1.1.kernel.priv.1,.inl ((NetRun.DenialVisit.Leaf.original hit).1.frame.mono
      RunGuardCold.Fresh.kept_files)⟩).weaken ?_⟩
  intro l d post
  obtain ⟨_,ready⟩ := finish post
  exact ⟨approachAnswer ready,peers.trans (reply he hw post),
    fun _ ne => answerOwner ready ne,.inl ready.runnable⟩

end Kernel.Proofs.Direct.ProcessSwitch.WaitImage
