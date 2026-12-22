import Kernel.Proofs.HighCopyIngressNetRxPrepare
import Kernel.Proofs.FamilyVmRxCopyDelivered
import Kernel.Proofs.RunServiceSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Direct.IngressFilter (Installed callCost ScheduledExit)
open Direct.RunService (Reading Payload Held)
open Direct.RunIngress.RxCopy (RingFromJ RingTick RxLive rxAccept rxDeliveredDeviceFrom)
open Direct.SlotModel.DwordCompare (rxStack)
open Direct.SlotModel.NetRun.Rx (Masked)
open Direct.SlotModel.StackOnly.HighCert (RxStart)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j h k : Nat} {x : View}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

theorem RxDecisionTick.ring {u v : PlatformState} {o : StepObs} (hw : valid w)
    (edge : Edge e sig k u v o)
    (s : RxDecisionTick w e sig b i a h pkt live f k u v o) : RingTick e sig b k u v o := by
  refine ⟨edge,.inl ?_⟩
  rcases s with tick | leaf
  · exact .slotTrace tick.checked.kernel.trace (fun _ _ bad => False.elim bad)
      (fun _ _ bad => False.elim bad)
  · have cpu := (Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw leaf).2
    exact cpu.cpu.preserves cpu.empty cpu.register

structure RxAtMask (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (x : View) (d a : PlatformState) (f : ByteArray) (j : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  kernel : KernelState c
  kept : Kept d c
  data : DataKept d c
  reading : Reading e sig b h pkt live j c
  frame : Frame RxCallInput (rxStack x 0x123fed0) c.cpu.external
  sp : (view c).regs[4] = 0x123fed0
  ring : (view c).regs[13] = 0x1605000
  id : (view c).regs[14] = bump pkt.id
  result : ∃ l g z, Reading e sig b h pkt live l g ∧
    ScheduledExit (effectiveCfg pin w.deviceMac) f w e a g ∧ Masked (view g) z ∧
    Matches z (view c) ∧ (z.pc = 0x2097c5 → RxStart pkt x.regs[6] x.regs[2] (view c) ∧
      RxLive (RunIngress.accept w) e sig b pkt x.regs[2] j)

theorem RxAtFilter.decidePlan (atF : RxAtFilter w e sig b h pkt live x d i a)
    (handler : KernelHandler w e sig)
    (config : Installed a.cpu.external (effectiveCfg pin w.deviceMac))
    (ring : RingFromJ e sig b i a) (cov : CoveredPrefix e sig b i)
    (pay : Payload a.cpu.external pkt.id pkt.metadata.offset.toNat f) (size : f.size = pkt.len) :
    Resume.PlanCost e sig (RxDecisionTick w e sig b i a h pkt live f) (callCost f.size + 3) i a
      (RxAtMask w e sig b h pkt live x d a f) := by
  obtain ⟨u,v,pre,mt,args,bp,bx,ptr,id⟩ := atF.call
  have plan := rxFilterMaskPlan handler pre mt atF.ready atF.kernel config atF.reading pay size
  refine plan.history.weaken ?_
  rintro j c ⟨path,_,l,g,head,held,done,out⟩
  obtain ⟨z,mask,mz⟩ := out.result
  have ret := done.result.toReturned
  have frame : Frame Direct.Inputs a.cpu.external c.cpu.external := by
    have fr := mz.mem
    rw [mask.ram] at fr
    exact ret.frame.trans fr
  refine ⟨out.ready,out.kernel,(atF.kept.trans done.kept).trans out.kept,
    (atF.data.trans done.data).trans out.data,out.reading,
    atF.frame.trans (frame.mono fun _ hp => hp.1),?_,?_,?_,l,g,z,head,done,mask,mz,?_⟩
  · rw [mz.regs,mask.keep 4 (by decide) (by decide)]
    have stk : (view a).sp = 0x123fec8 := by
      change (view a).regs[4] = _
      rw [mt.regs,pre.sp]
    change (view g).sp = _
    rw [ret.sp,stk]
    rfl
  · rw [mz.regs,mask.keep 13 (by decide) (by decide),ret.keep 13 (by decide) (by decide),
      mt.regs,pre.keep 13 (by decide) (by decide),ptr]
  · rw [mz.regs,mask.keep 14 (by decide) (by decide),ret.keep 14 (by decide) (by decide),
      mt.regs,pre.keep 14 (by decide) (by decide),id]
  · intro copy
    refine ⟨pre.copyStart mt args bp bx ret mask copy mz,?_⟩
    obtain ⟨whole,ends,flag⟩ := pre.flag
    have test : (view a).regs[15] = if whole then 1 else 0 := by rw [mt.regs,flag]
    have complete := ends.mp (((mask.complete ret test).mp copy).1)
    have packet := Direct.HighCopy.packet_at out.reading
    have bytes := pay.frame packet.small (by rw [size]; exact packet.fits)
      ((held.trans out.held).mono fun _ hp => .inr hp)
    have last := (path.traced atF.reading.scheduled.actual cov).1
    have history : RingFromJ e sig b j c := by
      obtain ⟨t,q,r,ls,run,seed,log,steps⟩ := ring
      exact ⟨t,q,r,ls,run,seed,log,steps.trans (path.map fun _ _ _ _ edge s =>
        RxDecisionTick.ring atF.ready.world edge s)⟩
    have eq := out.reading.scheduled.actual
    subst c
    exact (rxDeliveredDeviceFrom (cap := x.regs[2]) history last out.reading complete bytes size).toLive
      (rxAccept ret test mask copy)

end Kernel.Proofs.Direct.SlotModel.NetRow
