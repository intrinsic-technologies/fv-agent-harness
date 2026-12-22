import Kernel.Proofs.HighCopyIngressNetRxIssuing
import Kernel.Proofs.AssemblyQueueCut
import Kernel.Proofs.HighCopyIngressNetRxAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalEntry ServiceVisits QueueCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {j l : Nat} {ip : Addr}

theorem RxRestExit.adminLive (out : RxRestExit w e sig b j ip l y)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (queue : QueueCut e sig b j (traceWith e sig b j))
    (clean : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j) →
      (traceWith e sig b j).nic.dev.adminHead = 11 ∧
        (traceWith e sig b j).nic.dev.ctrl.failed = false) :
    ¬ Tx.nicOffline KernelLinkMap.pinned y →
      y.nic.dev.adminHead = 11 ∧ y.nic.dev.ctrl.failed = false := by
  intro up
  have hb := ent.here.boot
  have same := MacLog.flag_frame (m := (traceWith e sig b j).cpu.external) (r := y.cpu.external)
    (fun u => out.frame _ (rxKeepFlag u))
  have online : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j) :=
    fun down => up (same.trans down)
  obtain ⟨_,_,_,managed⟩ := queue online
  obtain ⟨_,ret,_⟩ := ent.tr.retirement
  have data := out.toRxCallExit.callSpan.map (Q := DmaRun.KernelData) fun _ _ _ _ _ tick =>
    ⟨(RxCallTick.words hb.1 tick).priv.1,
      fun u hu => .inr ((RxSite.events hb.1 (RxCallTick.site tick)).passive u hu)⟩
  exact rxAdminSpan hb managed.toMarked.toBetween ret ent.here.covered (clean online) data

end Kernel.Proofs.Direct.SlotModel.NetRow
