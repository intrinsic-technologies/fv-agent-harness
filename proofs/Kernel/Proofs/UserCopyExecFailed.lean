import Kernel.Proofs.ProcessParentCopy
import Kernel.Proofs.AssemblyExecLiveStop
import Kernel.Proofs.UserCopyNoEntryReap
import Kernel.Proofs.UserCopyCleanupTrace
import Kernel.Proofs.UserCopyOccupied
import Kernel.Proofs.UserCopyFsMark

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

omit [Kernel.Proofs.NetworkConfig] in
theorem execDriverLeafChecked {x : View} {n : Nat} {Q : View → Prop}
    (proof : CopyGuard.Fs.Proof n x Q) : CopyGuard.PhysicalJournal.Cert n x Q :=
  SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩) (proof.mono execDriverBytes)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

copy_plain_replay Kernel.Proofs.CopyExecFailed [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.CopyGuard.Fs.Proof,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execDriverLeaf =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execDriverLeafChecked,
  Kernel.Proofs.Direct.NetRun.DenialVisit.ServiceOrigin.guardPlan =>
    Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.ServiceOrigin.guardPlan,
  Kernel.Proofs.Direct.NetRun.DenialVisit.ServiceOrigin.leaves =>
    Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.ServiceOrigin.leaves,
  Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup.reapPlanOrigin =>
    Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup.reapPlanOrigin,
  Kernel.Proofs.Direct.SlotModel.ProcessExit.bindPositive =>
    Kernel.Proofs.Direct.CopyGuard.NoPlan.bindPositive,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace => Kernel.Proofs.Direct.CopyGuard.releaseTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.orphanTrace =>
    Kernel.Proofs.Direct.CopyGuard.orphanTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.followKernelSafe =>
    Kernel.Proofs.Direct.CopyGuard.Occupied.followKernelSafe
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecFailed.stopQ

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry ServiceVisits LiveQueueCut VisitInvariant)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a f : PlatformState} {k j l : Nat} {i : Fin 16} {ip : Addr}

theorem ExecFailed.stopChecked (v : ExecFailed w e sig b i j a l f)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (p : ExecProgress w e sig b k i l f) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b (ExecLiveResult w e sig b k i) l f := by
  obtain ⟨cost,pos,plan⟩ :=
    Kernel.Proofs.CopyExecFailed.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecFailed.stopQ
      v entry nr src cut words p
  have path := CopyGuard.offTrace plan v.state v.covered (fun step => step.2)
  exact ⟨cost,pos,path.map fun _ _ _ _ _ step => ⟨step.1.1,step.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
