import Kernel.Proofs.UserCopyCallerPoll
import Kernel.Proofs.UserCopyFreshEntry
import Kernel.Proofs.UserCopyPhysicalLift
import Kernel.Proofs.VisitPollQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly (Device)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry PollTickX pollEffects)
open SlotModel.Borrow.Poll (Stage PollExit pollJ)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l t n m : Nat} {i : Fin 16} {ip : Addr}
  {x y : View} {T : Check}

caller_plan [
  Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackC.trapCodeXR =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackUC.trapCodeXR,
  Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackS.trapCodeSR =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.ATrackUS.trapCodeSR,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.bind =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.bind,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.weaken =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.weaken,
  Kernel.Proofs.Direct.SlotModel.SysTransition.TrapCodeX.mono =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.SlotTrap.mono,
  Kernel.Proofs.Direct.SlotModel.SysTransition.followCodeXK =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.followCallerK,
  Kernel.Proofs.Direct.SlotModel.SysTransition.phaseTypedXZ =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.phaseGuardedXZ,
  Kernel.Proofs.Direct.SlotModel.SysTransition.pollPhysicalPlan =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.pollPhysicalCaller,
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeTameX =>
    Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeUC,
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeTameS =>
    Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeUS,
  Kernel.Proofs.Direct.SlotModel.SysTransition.phaseTypedX =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.phaseGuardedX,
  Kernel.Proofs.Direct.SlotModel.SysTransition.phaseTypedS =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.phaseGuardedS
] in
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.serviceBody
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.nonzeroBody

theorem physicalBodyChecked
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (cut : AtCut VisitInvariant w e sig b j l h)
    (active : CopyGuard.Active (traceWith e sig b) i l)
    (dev : Device w e sig b l h) (reg : RunService.Registration e sig b l h)
    (back : UserRun.TrapBacked h.cpu.external)
    (req : i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l 30)
    (plan : CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig T m l h
      (Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))))
    (proj : ∀ {u x y o}, T u x y o → PollTickX w e sig b (pollJ i) u x y o)
    (other : i ≠ 0 → ∀ {u}, Edge e sig u (traceWith e sig b u)
      (traceWith e sig b (u+1)) (obsWith e sig b u) →
      T u (traceWith e sig b u) (traceWith e sig b (u+1)) (obsWith e sig b u) →
      UserRun.TrapBacked (traceWith e sig b u).cpu.external → PassiveAccess e sig b u) :
    Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) m l h (fun t c =>
      Span e sig (PollTickX w e sig b (pollJ i)) l h t c ∧
      Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h))) t c) := by
  have act := cut.actual
  subst h
  have cal := (cut.extra ⟨j,cut.order,src.user.cpu.ready.slot.user.cpl⟩).calibrated
  have bounded := CopyGuard.onTrace (P := T)
    (CopyGuard.Caller.PlanCost.history plan) rfl cut.covered active
    (fun hit => (proj hit).1.1.2.2.2.2.1.priv)
  refine (CopyGuard.guardedUpdatePlan (H := VisitInvariant) cut.boot cut.covered dev reg cut.balance cal
    cut.held bounded (fun _ hit => ⟨(proj hit).1.strong,(proj hit).1.1.2.2.2.2.1⟩) ?_).weaken
    (fun out => ⟨out.1.map fun _ _ _ _ _ hit => proj hit,out.2.2⟩)
  intro u _ path edge hit
  have sp := path.map (Q := PollTickX w e sig b (pollJ i)) fun _ _ _ _ _ tick => proj tick
  refine (pollEffects cut.boot edge (proj hit) (pollJ.nic cut.boot.1 i) ?_).update
  by_cases zero : i = 0
  · subst i
    exact .request (serviceRequest cut.boot.1 cut.covered rfl (req rfl) sp)
  exact other zero edge hit (handlerBacking back sp)

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
