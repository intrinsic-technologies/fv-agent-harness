import Kernel.Proofs.ProcessFileRegularDispatch
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ClockCall.Handler
import Kernel.Proofs.VisitRandomQueue
import Kernel.Proofs.VisitClockQueue
import Kernel.Proofs.PrepMapSeekEntry

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte onReads)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {P : Ram → Prop}

private theorem recordsOfRead {q : Addr} (h : ReadByte q) : FsRun.Records q := by
  rcases h with tab | row
  · exact tab.records
  exact ⟨by omega,by omega⟩

variable [Kernel.Proofs.NetworkConfig]

theorem randomRow (frame : ∀ {m n}, Frame ReadByte m n → P m → P n)
    (scalar : ScalarRow P) : CallRow P (fun nr => nr = 33) := by
  intro w e sig b j i n ip last entry call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 33 := BitVec.eq_of_toNat_eq num
  have hw : valid w := entry.here.boot.1
  obtain ⟨_,plan⟩ := SlotModel.RandomRow.entryPlan call nr
  obtain ⟨l,c,lo,hi,_,atC,k,a,pre,_,ent,hist,_,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩ :=
    ProcessSwitch.byUser plan (fun s => (Prefix.passive (b := b) hw s).1.priv)
      rfl entry.here.covered next.order next.user
  have hd33 : SlotModel.SysTransition.Handler y 33 0x200cae x := by
    rw [nr] at hd
    exact hd
  have start : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted entry.here.boot).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  have hm : restricted w c.cpu.external :=
    SlotModel.UserAlloc.Vm.restrictedSpan (model := b)
      ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
        (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked)) start
  have inp := SlotModel.RandomRow.entryInputs call entry.src pre hist sel fresh hd33 mt
  obtain ⟨_,run⟩ := SlotModel.RandomRow.bodyPaired (sig := sig) (l := l) hw call.env b inp sel.root hm
  obtain ⟨t,d,le,stop,span,atD,⟨spanR,_,⟨⟨res,kc⟩,_⟩⟩,_⟩ :=
    ProcessSwitch.byUser run (fun hit => hit.2.1.2.2.2.2.1.priv) atC (cov.mono hi) hi next.user
  have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c t d :=
    span.map fun _ _ _ _ _ h => .inr (.inr h.2)
  have secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.RandomRun.UserWrite i) w e sig) l c t d :=
    span.map fun _ _ _ _ _ h => (SlotModel.SysTransition.CodeCheck.control h.1.1).1
  have mx : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR d.cpu.MXCSR :=
    RunGuardCold.mxcsrSpan spanR fun h =>
      (SlotModel.SysTransition.CodeCheck.check (h.1.widen h.2)).1.2
  have rp := SlotModel.RandomRow.randomFinish entry.src call pre ent hist sel.ready sel.kernel
    kp dk fresh hd33 mt body secure mx res kc
  obtain ⟨_,_,_,_,_,_,z,out,rel,_⟩ := res
  have value : (view d).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
    rw [rel.regs]
    exact out.active
  have keep : Frame ReadByte (traceWith e sig b j).cpu.external d.cpu.external := by
    refine (ent.frame.mono fun _ hp => ReadByte.input hp).trans ?_
    refine ((RunGuardCold.Fresh.toEntry fresh hd33 mt).mono fun _ hp => onReads i hp).trans ?_
    exact (out.frame.mono fun _ hp => SlotModel.RandomRow.below_protected _ (recordsOfRead hp).2).trans
      (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ (ReadByte.input hp))
  subst d
  exact scalar entry call cov next stop rp value (by omega) (frame keep old)

theorem clockRow (frame : ∀ {m n}, Frame ReadByte m n → P m → P n)
    (scalar : ScalarRow P) : CallRow P (fun nr => nr = 32) := by
  intro w e sig b j i n ip last entry call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 32 := BitVec.eq_of_toNat_eq num
  have hb := entry.here.boot
  have hw : valid w := hb.1
  obtain ⟨_,plan⟩ := SlotModel.ClockRow.entryPlan call nr
  obtain ⟨l,c,lo,hi,spanE,atC,k,a,pre,_,ent,hist,delay,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩ :=
    ProcessSwitch.byUser plan (fun s => (Prefix.passive (b := b) hw s).1.priv)
      rfl entry.here.covered next.order next.user
  have hd32 : SlotModel.SysTransition.Handler y 32 0x200cae x := by
    rw [nr] at hd
    exact hd
  have start : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted hb).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  have hm : restricted w c.cpu.external :=
    SlotModel.UserAlloc.Vm.restrictedSpan (model := b)
      ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
        (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked)) start
  have now := spanE.fold (fun q v => v.stepNum = q ∧ v.tsc = e.clock.sample q)
    (SlotModel.ClockRow.traceTicks hb entry.here.inv.1) (fun _ _ _ _ prev move _ => move.clock prev.1 prev.2)
  have clocks : Frame SlotModel.NanoTime.Sys.clockBytes (traceWith e sig b (j+1)).cpu.external
      c.cpu.external :=
    spanE.fold (fun _ z => Frame SlotModel.NanoTime.Sys.clockBytes
        (traceWith e sig b (j+1)).cpu.external z.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (s.frame.mono fun _ hp => .inr (.inl hp))
  obtain ⟨_,_,_,base⟩ := entry.calibrated.frame (show j+1 ≤ l by omega) clocks
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l c :=
    hist.map fun _ _ _ _ _ s => s.request.kernel
  have res0 := entry.src.resources
  have issued := BootLayout.resourceIssued res0.io res0.dma call
  have mid := BootLayout.resourcePidSpan hw issued.1 issued.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 steps
  have hr := SlotModel.HighCert.Ready.ofImage sel.ready sel.image dma
  have csel := SlotModel.NanoTime.Sys.selected fresh.toCaller Direct.NanoTime.Sys.dispatchStack
    (SlotModel.ClockRow.stack_sp fresh) hd32 mt
  have slots := SlotModel.ClockRow.slotsAt hw fresh steps
  have layout : Direct.UserMap.LayoutWords y.ram := by
    refine io.data.frame fun p hp => ?_
    have r : FsRun.Records p := by
      unfold Direct.UserMap.layoutArea Window at hp
      exact ⟨by omega,by omega⟩
    refine (csel.frame p ⟨r.input,?_⟩).symm
    unfold Window
    rw [SlotModel.NanoTime.Sys.ClockRow.stack_nat]
    unfold FsRun.Records at r
    omega
  have backed : UserRun.SlotBacked y.ram i := (io.slots i).frame fun p hp => (slots i p hp).symm
  obtain ⟨_,handler⟩ := SlotModel.ProcessClock.handlerPlan pre ent hist delay fresh csel base
    (SlotModel.kernelHandler call.env) hr sel.kernel layout backed now.1 now.2
  have run := SlotModel.ClockRow.pairClock hw b handler sel.root hm
  obtain ⟨t,d,le,stop,span,atD,⟨res,_⟩,_⟩ :=
    ProcessSwitch.byUser run (fun hit => hit.2.1.2.2.2.2.1.priv) atC (cov.mono hi) hi next.user
  have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c t d :=
    span.map fun _ _ _ _ _ h => .inr (.inr h.2)
  have secure : Span e sig (SlotModel.HighCert.KernelSecure (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) l c t d :=
    span.map fun _ _ _ _ _ h => NetRun.DenialVisit.ClockCall.Tick.secure h.1.1.plain
  have mx : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR d.cpu.MXCSR :=
    RunGuardCold.mxcsrSpan span fun h => h.1.1.plain.1.1.2.2.2
  obtain ⟨hc,kc,kt,dt,z,⟨pc,sp,bx,r15,value,fr⟩,rel,_⟩ := res
  have rp := SlotModel.NanoTime.Sys.ClockRow.clockFinish entry.src call pre ent hist sel.ready kp dk
    fresh csel.frame body secure mx hc kc kt dt pc sp bx r15 fr rel
  have active : (view d).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
    rw [rel.regs]
    exact value
  have keep : Frame ReadByte (traceWith e sig b j).cpu.external d.cpu.external := by
    refine (ent.frame.mono fun _ hp => ReadByte.input hp).trans ?_
    refine (fresh.frame.mono fun _ hp => (onReads i hp).2).trans ?_
    exact (fr.mono fun _ hp => SlotModel.NanoTime.Sys.ClockRow.records_intact (recordsOfRead hp)).trans
      (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ (ReadByte.input hp))
  subst d
  exact scalar entry call cov next stop rp active (by omega) (frame keep old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
