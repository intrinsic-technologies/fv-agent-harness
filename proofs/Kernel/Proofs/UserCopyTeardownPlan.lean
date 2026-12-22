import Kernel.Proofs.UserCopyAdminRun
import Kernel.Proofs.UserCopyTeardownFlag
import Kernel.Proofs.UserCopyPhysical
import Kernel.Proofs.NicBarNetTxTeardownPlan

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option autoImplicit false

copy_plain_replay Kernel.Proofs.CopyTeardown [] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.sqRunNext
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.cqBranch
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.plan

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.NetRow.VisitTx (FailedCut Returned)
open NetRun.DenialVisit (VisitInvariant)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {ip : Addr}

theorem teardownPlan (call : IssuedCall w e sig b j 0 n ip) (cut : FailedCut w e sig b j a k c)
    (tables : NicBar.Tables c.cpu.external c.cpu.CR3)
    (head : c.nic.dev.adminHead = 11) (clean : c.nic.dev.ctrl.failed = false) :
    PhysicalPlan VisitInvariant w e sig b
      (fun l y => Returned w e sig b j a l y ∧ Tx.nicOffline FsRun.lm y) k c := by
  obtain ⟨steps,pos,path⟩ :=
    Kernel.Proofs.CopyTeardown.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.plan
      call cut tables head clean
  have cur := cut.live.cut
  refine ⟨steps,pos,?_⟩
  exact (offTrace path cur.actual cur.covered (fun s => s.2)).map fun _ _ _ _ _ s =>
    ⟨s.1.1,s.2⟩

end Kernel.Proofs.Direct.CopyGuard
