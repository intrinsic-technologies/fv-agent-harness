import Kernel.Proofs.UserCopyExecSweepImage
import Kernel.Proofs.UserCopyPhysicalLift
import Kernel.Proofs.AssemblyExecProgress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k j n : Nat} {i : Fin 16} {ip : Addr}

theorem CommitInput.sweepChecked (cut : CommitInput w e sig b k i ip j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i) (other : i ≠ 0)
    (inode : ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2)
    (p : ExecProgress w e sig b k i j a)
    (active : CopyGuard.Active (traceWith e sig b) i j) :
    Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b)
      (execImageCost i (view a)) j a (fun l c =>
        ExecImageVisit w e sig b k i j a n l c ∧ ExecProgress w e sig b k i l c ∧
          CopyGuard.Active (traceWith e sig b) i l) := by
  have actual := cut.state
  subst a
  have at0 := entry.backedVisit.forgetBacking.cut p.physical
  have hb := at0.boot
  have path := cut.imageRouteChecked other inode ordinary
  have checked := CopyGuard.onTraceKeep path rfl cut.covered active
    (fun tick => (ExecImageTick.guarded hb.1 (ExecImageTickS.old tick)).priv)
  have plan := CopyGuard.passivePlan (H := VisitInvariant) hb cut.covered cut.common.device
    cut.registered at0.balance (at0.extra cut.seen).calibrated at0.held checked
    (fun tick => ⟨ExecImageTick.strong (ExecImageTickS.old tick) b,
      ExecImageTick.guarded hb.1 (ExecImageTickS.old tick)⟩)
    (fun _ _ edge hit => ExecImageTickS.visitEffects hb edge hit)
  apply plan.history.weaken
  rintro l c ⟨steps,_,preserved,v,call⟩
  have phys := steps.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
  have guarded := v.path.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ tick => ExecImageTick.guarded hb.1 tick
  exact ⟨v,⟨p.physical.trans phys,p.guarded.trans guarded,
    (v.guardsFrom cut).mono fun _ hp => .inr hp,
    fun u ne => (p.fds u ne).trans (call.peerFds u ne),p.queue.trans call.queueFrame⟩,preserved⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
