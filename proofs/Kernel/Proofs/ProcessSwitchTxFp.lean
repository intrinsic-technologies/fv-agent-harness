import Kernel.Proofs.ProcessSwitchTxFpPlans
import Kernel.Proofs.ProcessSwitchReplyFp
import Kernel.Proofs.ServiceNoFileTimeSimdPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant PhysicalTick debugProtection)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.NetRow (rxPrefixGuarded)
open SlotModel.NetRow.VisitTx (Answered dispatchTyped)
open SlotModel.NetRow.VisitTx.Clean (cpuData through)
open SlotModel.FsRun.FamilyFiles.FstatVisit (ordinaryCallPlanKeep)
open Kernel.Proofs.TxFpReplay.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx (AtFailure)
open Kernel.Proofs.TxFpReplay.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean (handlerPlan reply)
open TxFp (Tracked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 920000
set_option pp.structureInstances false

theorem txApproach {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n l : Nat} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m a, j < m ∧ m ≤ l ∧ Approach w e sig b m a ∧ FpHeld 0 (traceWith e sig b j) a := by
  have src := entry.src.user
  have svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j :=
    ⟨(src.system.roles.boot 0 (.inl src.runnable) (by decide)).1,
      src.cpu.ready.slot.active,src.current⟩
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have basic := handlerEntry entry
  have hw := entry.here.boot.1
  obtain ⟨cost,len,raw⟩ := dispatchTyped basic call svc nr
  have first := ordinaryCallPlanKeep basic (debugProtection entry.here.boot) raw fun s => .inl s
  have head := first.history.map (Q := Tracked VisitInvariant w e sig b)
    fun _ _ _ _ _ s => ⟨s.1,prefixSimd s.2⟩
  obtain ⟨m,joined⟩ := RunGuardCold.Cost.bindVariable head
    (S := fun k c =>
      Span e sig DmaRun.KernelData (j+1) (traceWith e sig b (j+1)) k c ∧
      (Answered w e sig b j k c ∨ AtFailure w e sig b j ip k c)) (by
      rintro t x ⟨pre,_,dispatch⟩
      have init := basic.cut (pre.map (Q := PhysicalTick VisitInvariant w e sig b)
        fun _ _ _ _ _ s => s.1)
      have cpu := rxPrefixGuarded b hw dispatch.path
      have data := cpu.map (Q := DmaRun.KernelData) fun _ _ _ _ _ s => cpuData s
      obtain ⟨size,_,path⟩ := handlerPlan dispatch ent call nr init queue.1
      exact ⟨size,path.weaken fun out => ⟨data.trans out.1,out.2⟩⟩)
  obtain ⟨r,run⟩ := RunGuardCold.Cost.bindVariable joined (S := Answered w e sig b j) (by
    rintro k c ⟨hist,done | ⟨u,x,dispatch,body,fail⟩⟩
    · exact ⟨0,.here done⟩
    have good := through ent call queue.1 queue.2 hist fun off => fail.up (dispatch.down off)
    obtain ⟨size,_,cleanup⟩ :=
      Kernel.Proofs.TxFpReplay.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.plan
        call fail (dispatch.failedTables fail) good.1 good.2
    refine ⟨size+14,cleanup.history.bind (m := 14) ?_⟩
    rintro t y ⟨after,_,ret,_⟩
    exact (reply ret (SlotModel.kernelHandler call.env) dispatch (body.trans after)).weaken
      fun out => out.2.2)
  obtain ⟨k,c,lo,hi,full,_,done⟩ :=
    byUser run (fun step => step.1.priv) rfl entry.here.covered lt user
  have phys := full.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
  obtain ⟨_,ready⟩ := done.stop ent call phys (by omega)
  have kept := simdSpan full fun _ step => step.2
  exact ⟨k,c,by omega,hi,approachAnswer ready,
    .inl ⟨ready.waitingScan.owner,(callSimd call).trans kept⟩⟩

end Kernel.Proofs.Direct.ProcessSwitch
