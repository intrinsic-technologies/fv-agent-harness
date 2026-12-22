import Kernel.Proofs.ProcessSwitchImageNetTime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.ImageNet
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall OutsideS)
open SlotModel.NetRow
open PipeRetry (Bound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 660000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i v : Fin 16} {j k d n : Nat} {ip : Addr} {o : StepObs}

theorem barSlot (hw : valid w) (step : NicBar.KernelChecked w e sig k a c o) (v : Fin 16) :
    Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  rcases step with irq | ⟨_,_,_,ret⟩
  · exact irq.stable.mono fun p hp => (SlotModel.NanoTime.slot_outside hw v p hp).1
  exact ret.frame.mono fun _ hp hit => RunSecurity.nic_outside_slot hw hit v hp

theorem rxSlot (hw : valid w) (hit : RxSite w e sig b j k a c o) (ne : v ≠ 0) :
    Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  rcases hit with pre | leaf | load | ⟨_,_,_,_,_,_,filter⟩ |
    ⟨_,_,_,_,_,_,copy⟩ | sq | ⟨_,_,_,bell⟩
  · exact prefixSlot hw pre v
  · exact kernelSlot hw leaf.1.1.kernel v
  · exact load.stable.mono fun p hp => (SlotModel.NanoTime.slot_outside hw v p hp).1
  · exact filter.stable.mono fun p hp => (SlotModel.NanoTime.slot_outside hw v p hp).1
  · refine secureSlot hw copy.secure.1 v ?_
    rintro _ hp _ ⟨_,_,access,_⟩
    exact disjoint ne hp (userByteAddress_in_slot access)
  · refine secureSlot hw sq.secure v ?_
    intro p hp _ write
    change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at write
    have := UserState.slot_high hp
    omega
  exact barSlot hw bell.kernel v

theorem rxTick (hw : valid w) (hit : RxMatchedTick w e sig b j k a c o) : Tick 0 k a c o := by
  have ans := RxRestTick.answer hw hit.rest
  exact ⟨hit.1.1.priv,ans.files.2.2,ans.tables,
    fun _ ne => rxSlot hw (RxCallTick.site hit.1.1.tick) ne⟩

theorem rxCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 35)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < d) (bound : Bound e sig b d) : Cut w e sig b j i d := by
  obtain rfl := serviceSlot entry.src svc
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have res : RxResident e sig b j (traceWith e sig b j) := by
    intro up
    obtain ⟨_,h,_,managed⟩ := queue.1 up
    exact ⟨h,managed.toMarked.toBetween.toResident⟩
  obtain ⟨_,_,plan⟩ := rxAnswerPlanGuard (handlerEntry entry) call svc nr
    (rxCallCutOfEntry ent call res)
  refine ofPlan entry lt bound plan (fun _ hit => rxTick entry.here.boot.1 hit) ?_
  rintro _ _ ⟨out,stop⟩
  exact ⟨stop,fun _ ne => OutsideS.held rxApart out.frame ne,OutsideS.fx rxApart out.frame⟩

end Kernel.Proofs.Direct.ProcessSwitch.ImageNet
