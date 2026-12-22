import Kernel.Proofs.NetRunPendingDenialFault
import Kernel.Proofs.AssemblyDenialHistory
import Kernel.Proofs.FlowCertAssemblyPending
import Kernel.Proofs.UserFaultSurvivorRestoreReturns
import Kernel.Proofs.ScheduleRunCr3

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (stateWord)
open SlotModel.FaultDispatch (RestorePoint)
open SlotModel.SysTransition (FastResult)
open Schedule (active_slot)
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c y z f g : PlatformState} {v u i : Fin 16} {k q l m t : Nat} {ret : Addr}

def AnswerFrom (s : TraceStates) (q l : Nat) (y : PlatformState) : Prop :=
  ∀ v, Waiting (s q) v → (∀ t, q ≤ t → t ≤ l → Transport.live lm (s t) v) → Answer y v

theorem AnswerFrom.restart {s : TraceStates} {q' : Nat} (h : AnswerFrom s q' l y) (le : q ≤ q')
    (le' : q' ≤ l)
    (keep : ∀ v, Waiting (s q) v → (∀ t, q ≤ t → t ≤ q' → Transport.live lm (s t) v) →
      Waiting (s q') v) :
    AnswerFrom s q l y :=
  fun v wait live => h v (keep v wait fun t lo hi => live t lo (Nat.le_trans hi le'))
    fun t lo hi => live t (Nat.le_trans le lo) hi

theorem Answer.kernel (priv : y.cpu.CPL = 0) (wait : Waiting y v) : Answer y v :=
  ⟨fun use => by have := priv.symm.trans use.1; contradiction,fun _ => wait⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem using_of_user (h : UserRun.AtUser w sig t u y) : UsingSlot y u := by
  refine ⟨h.ready.slot.user.cpl,?_⟩
  unfold Transport.active
  rw [h.ready.slot.root,active_slot]

omit [Kernel.Proofs.NetworkConfig] in
theorem Answer.other (h : UserRun.AtUser w sig t u y) (ne : v ≠ u) (wait : Waiting y v) :
    Answer y v :=
  ⟨fun use => absurd (Option.some.inj (use.2.symm.trans (using_of_user h).2)) ne,fun _ => wait⟩

theorem cleanupWaiting (h : RunGuardCold.FaultDecision w e sig b k x y i m t c)
    (user : UsingSlot x i) (wait : Waiting x v) (away : ¬ UsingSlot x v) : Waiting c v :=
  h.waitingKept (fun eq => away (eq ▸ user)) wait.1 wait.2

theorem installWaiting (p : RestorePoint w e sig b q z u ret l f) (wait : Waiting z v) :
    Waiting f v :=
  ⟨(SlotModel.NetRun.Denial.restorePoint_state p v).trans wait.1,
    SlotModel.NetRun.Denial.PendingAll.restorePoint p v wait.1 wait.2⟩

theorem savedAnswer (hw : valid w) (p : RestorePoint w e sig b q z u ret l f)
    (out : FastResult w f u ret (view f) g) (cpu : UserRun.AtUser w sig m u g)
    (wait : Waiting z v) : Answer g v := by
  have kept := installWaiting p wait
  by_cases same : v = u
  · subst same
    exact ⟨fun _ => out.rax.trans kept.2.1,fun no => absurd (using_of_user cpu) no⟩
  · exact Answer.other cpu same ⟨(Assembly.Slice.PeerFrame.fast hw out same).state.trans kept.1,
      SlotModel.NetRun.Denial.PendingKept.fast hw out v same kept.1 kept.2⟩

theorem freshAnswer {entry sp : Addr} (p : RestorePoint w e sig b q z u ret l f)
    (ctx : RoleLoader.Context f.cpu.external u entry sp)
    (out : RunGuardCold.FreshTrapVisit w e sig u ret entry sp l f t y)
    (wait : Waiting z v) : Answer y v := by
  have kept := installWaiting p wait
  by_cases same : v = u
  · subst same
    have bad : (0 : BitVec 32) = 1 := kept.2.2.symm.trans ctx.mode
    exact absurd bad (by decide)
  · exact Answer.other out.atUser same ⟨out.stateKept same kept.1,out.pendingKept v same kept.1 kept.2⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
