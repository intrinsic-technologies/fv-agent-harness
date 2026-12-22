import Kernel.Proofs.UserCopyNetTxPrefix
import Kernel.Proofs.UserCopyNetTxBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {ip : Addr}

theorem untilStopCopy (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (queue : LiveQueue e sig b j (traceWith e sig b j)) :
    CopyGuard.PhysicalPlan VisitInvariant w e sig b (fun k c =>
      Closed w e sig b j k c ∨ (AtFailure w e sig b j ip k c ∧ Good c))
      (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨m,pos,head⟩ := dispatchPlanCopy ent.backedVisit.forgetBacking call svc nr
  obtain ⟨len,joined⟩ := RunGuardCold.Cost.bindVariable head
    (S := fun k c =>
      Span e sig DmaRun.KernelData (j+1) (traceWith e sig b (j+1)) k c ∧
      (Answered w e sig b j k c ∨ AtFailure w e sig b j ip k c)) (by
    rintro i a ⟨active,d,init⟩
    have cpu := rxPrefixGuarded b ent.here.boot.1 d.path
    have pre := cpu.map (Q := DmaRun.KernelData) fun _ _ _ _ _ s => cpuData s
    obtain ⟨cost,_,path⟩ :=
      Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.handlerPlan
        d ent call nr init queue.1
    have phys := CopyGuard.onTrace (P := PhysicalTick VisitInvariant w e sig b) path
      init.actual init.covered active (fun s => s.priv)
    exact ⟨cost,phys.weaken fun out => ⟨pre.trans out.1,out.2⟩⟩)
  refine ⟨m+len,by omega,joined.history.weaken ?_⟩
  rintro k c ⟨steps,time,hist,out⟩
  have old := steps.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
  rcases out with done | fail
  · exact .inl (close (done.close ent call svc old (by omega)) fun up =>
      through ent call queue.1 queue.2 hist fun off => up (done.down off))
  · refine .inr ⟨fail,through ent call queue.1 queue.2 hist ?_⟩
    obtain ⟨_,_,d,_,cut⟩ := fail
    exact fun off => cut.up (d.down off)

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
