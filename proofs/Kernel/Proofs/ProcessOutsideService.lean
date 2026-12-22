import Kernel.Proofs.ProcessOutsideCases
import Kernel.Proofs.ProcessOutsideNetRx
import Kernel.Proofs.ProcessOutsideNetTxBody
import Kernel.Proofs.ProcessOutsideNetTxTeardown
import Kernel.Proofs.ProcessOutSchedulePlan
import Kernel.Proofs.ProcessFilesTokenPeers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.NetRow.VisitTx (FailedCut Returned)
open NetRun.DenialVisit (VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem Send.teardown {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j k : Nat} {a c : PlatformState} {n : Nat} {ip : Addr}
    (call : IssuedCall w e sig b j 0 n ip) (cut : FailedCut w e sig b j a k c)
    (tables : NicBar.Tables c.cpu.external c.cpu.CR3)
    (head : c.nic.dev.adminHead = 11) (clean : c.nic.dev.ctrl.failed = false) :
    Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalPlan
      VisitInvariant w e sig b
      (fun l y => Returned w e sig b j a l y ∧ Tx.nicOffline FsRun.lm y) k c := by
  obtain ⟨m,pos,path⟩ :=
    Kernel.Proofs.OutsideNet.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.plan
      call cut tables head clean
  exact ⟨m,pos,Resume.PlanCost.map path fun _ _ _ _ _ hit =>
    ⟨hit.1,hit.2.mono fun _ hp => Send.inside hp⟩⟩

theorem serviceRows : ServiceRows := by
  intro w e sig b j i n ip t ent call num svc _ lt
  rcases (Or.symm num) with token | num
  · exact ofFilePlan ent lt ((ProcessFiles.Token.withPeers ent call token).weaken fun stop => stop.1)
  rcases num with tx | rx
  · have start := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry ent
    have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue ent
    obtain ⟨_,_,plan⟩ :=
      Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.queueOf
        Send.teardown start call ⟨tx,svc⟩ queue
    exact fromPlan ent lt plan.toPrefix (Preserves.of_step fun _ h => ScheduleProof.inodeUpdate h.2)
      (fun _ stop => .answer stop.1)
  exact Net.receive ent call (BitVec.eq_of_toNat_eq (by simpa using rx)) svc lt

end Kernel.Proofs.Direct.ProcessOutside
