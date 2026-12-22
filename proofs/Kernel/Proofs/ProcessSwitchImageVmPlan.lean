import Kernel.Proofs.ProcessSwitchImageVmSpec
import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.FsSyscallNoAllocUsed
import Kernel.Proofs.ProcessRingsRows
import Kernel.Proofs.ProcessRunCallReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.VmImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.FsRecovery.Close (UsedAt)
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.Schedule (stateWord)
open RunGuardCold (AnswerReady)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k l n d : Nat} {i v : Fin 16} {ip r : Addr} {o : StepObs}

structure Tick (_k : Nat) (a c : PlatformState) (_o : StepObs) : Prop where
  priv : a.cpu.CPL = 0
  rows : ∀ p, UsedAt a.cpu.external p → Frame (BootRow p) a.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Tick.files (priv : a.cpu.CPL = 0)
    (fr : Frame Registry.fileBytes a.cpu.external c.cpu.external) : Tick k a c o :=
  ⟨priv,fun _ _ => fr.mono fun _ hp =>
    .inr ⟨Nat.le_trans (by decide) hp.bounds.1,Nat.lt_of_lt_of_le hp.bounds.2 (by decide)⟩⟩

theorem Tick.pid (hw : valid w) (h : PidStep w e sig k a c o) : Tick k a c o :=
  .files (h.guarded hw).priv h.files

structure Finish (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (l : Nat) (c : PlatformState) : Prop where
  stop : Approach w e sig b l c
  caller : stateWord c.cpu.external i ≠ 2
  image : ∀ v, v ≠ i → Transport.live ProcessRun.lm c v →
    Frame (IssueBytes v) (traceWith e sig b j).cpu.external c.cpu.external ∧
    Frame (UserState.Reads v) (traceWith e sig b j).cpu.external c.cpu.external ∧
    Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external c.cpu.external ∧
    SlotModel.Schedule.owner c.cpu.external ≠ SlotModel.SysTransition.slotWord (some v)

theorem Finish.peer (out : Finish w e sig b j i l c) (v : Fin 16) (ne : v ≠ i)
    (live : Transport.live ProcessRun.lm c v) :
    Frame (IssueBytes v) (traceWith e sig b j).cpu.external c.cpu.external ∧
    Frame (UserState.Reads v) (traceWith e sig b j).cpu.external c.cpu.external :=
  ⟨(out.image v ne live).1,(out.image v ne live).2.1⟩

theorem Finish.answer (ready : AnswerReady w e sig b (UserResources w) i r l c)
    (frames : ∀ v, v ≠ i →
      Frame (IssueBytes v) (traceWith e sig b j).cpu.external c.cpu.external ∧
      Frame (UserState.Reads v) (traceWith e sig b j).cpu.external c.cpu.external ∧
      Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external c.cpu.external) :
    Finish w e sig b j i l c :=
  ⟨approachAnswer ready,fun bad => absurd (ready.runnable.symm.trans bad) (by decide),
    fun v ne _ =>
      let fr := frames v ne
      ⟨fr.1,fr.2.1,fr.2.2,answerOwner ready ne⟩⟩

def Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) : Prop :=
  Resume.Plan e sig Tick (j+1) (traceWith e sig b (j+1)) (Finish w e sig b j i)

def Rows (accepts : Nat → Prop) : Prop :=
  ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → accepts (ProcessView.nr (traceWith e sig b) j) →
    Plan w e sig b j i

theorem Plan.cut (plan : Plan w e sig b j i)
    (cov : CoveredPrefix e sig b (j+1)) (lt : j < d)
    (absent : ¬ Tick d (traceWith e sig b d) (traceWith e sig b (d+1)) (obsWith e sig b d)) :
    ∃ l, j < l ∧ l ≤ d ∧
      Span e sig Tick (j+1) (traceWith e sig b (j+1)) l (traceWith e sig b l) ∧
      Finish w e sig b j i l (traceWith e sig b l) := by
  have early {t x} (path : Span e sig Tick (j+1) (traceWith e sig b (j+1)) t x) : t ≤ d :=
    Nat.le_of_not_lt fun more => absent ((path.traced (b₀ := b) rfl cov).2.2 d lt more)
  unfold Plan at plan
  rcases plan.until (Nat.le_succ_of_le (show j+1 ≤ d from lt)) with ⟨l,c,path,_,out⟩ | ⟨c,path⟩
  · have actual := (path.traced (b₀ := b) rfl cov).2.1
    subst c
    exact ⟨l,SlotModel.FaultDispatch.RolesCut.span_le path,early path,path,out⟩
  exact (Nat.not_succ_le_self _ (early path)).elim

theorem Rows.images {accepts : Nat → Prop} (rows : Rows accepts) : ImageCalls accepts := by
  intro w e sig b j i n ip d v entry call nr ne lt _ user live
  obtain ⟨l,jl,ld,_,out⟩ := (rows entry call nr).cut call.covered lt
    (fun hit => absurd (hit.priv.symm.trans user) (by decide))
  exact ⟨l,jl,ld,out.stop,out.image v ne (live l (Nat.le_of_lt jl) ld)⟩

end Kernel.Proofs.Direct.ProcessSwitch.VmImage
