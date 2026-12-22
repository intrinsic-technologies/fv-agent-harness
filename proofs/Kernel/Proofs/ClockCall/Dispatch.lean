import Kernel.Proofs.ClockCall.Handler
import Kernel.Proofs.ClockCall.Boot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ClockRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall ScheduledAnswer)
open RunGuardCold (AnswerReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

def Saved (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) : Resume.Post := fun q d =>
  ∃ m r, ScheduledAnswer w e (traceWith e sig b) j i r d ∧
    AnswerReady w e sig b (UserResources w) i r q d ∧
    ProcessClock.ClockReceipt e sig b j m q i d.cpu.external r ∧
    NetRun.Calibration.BootReading e sig b m

theorem receiptPlan (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 32) :
    ∃ m, Resume.PlanCost e sig (CallTick i w e sig b) m (j+1) (traceWith e sig b (j+1))
      (Saved w e sig b j i) := by
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have he := call.env
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨c0,plan1⟩ := entryPlan call nr
  have mem0 : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted hb).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  refine Exists.elim (RunGuardCold.Cost.bindVariable
    (plan1.history.map (Q := CallTick i w e sig b) fun _ _ _ _ _ s => .inl s)
    (S := Saved w e sig b j i) ?_) fun _ p => ⟨_,p⟩
  rintro l c ⟨spanE,_,k,a,pre,lo0,ent,hist,lo,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
  have hd32 : SysTransition.Handler y 32 0x200cae x := by
    rw [nr] at hd
    exact hd
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l c :=
    hist.map fun _ _ _ _ _ s => s.request.kernel
  have hm : restricted w c.cpu.external :=
    UserAlloc.Vm.restrictedSpan (model := b)
      ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
        (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked)) mem0
  have now := spanE.fold (fun q v => v.stepNum = q ∧ v.tsc = e.clock.sample q)
    (traceTicks hb entry.here.inv.1) (fun _ _ _ _ prev move _ => move.clock prev.1 prev.2)
  have frClock : Frame NanoTime.Sys.clockBytes (traceWith e sig b (j+1)).cpu.external
      c.cpu.external :=
    spanE.fold (fun _ z => Frame NanoTime.Sys.clockBytes
        (traceWith e sig b (j+1)).cpu.external z.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (s.frame.mono fun _ hp => .inr (.inl hp))
  obtain ⟨m,⟨_,reading⟩,_,base⟩ := entry.calibrated.frame (show j+1 ≤ l by omega) frClock
  have res0 := entry.src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have hr : HighCert.Ready w e c := HighCert.Ready.ofImage sel.ready sel.image dma
  have csel := NanoTime.Sys.selected fresh.toCaller Direct.NanoTime.Sys.dispatchStack
    (stack_sp fresh) hd32 mt
  have slots := slotsAt hw fresh steps
  have layout : Direct.UserMap.LayoutWords y.ram := by
    refine io.data.frame fun p hp => ?_
    have r : Direct.FsRun.Records p := by
      unfold Direct.UserMap.layoutArea Window at hp
      exact ⟨by omega,by omega⟩
    refine (csel.frame p ⟨r.input,?_⟩).symm
    unfold Window
    rw [NanoTime.Sys.ClockRow.stack_nat]
    unfold Direct.FsRun.Records at r
    omega
  have backed : UserRun.SlotBacked y.ram i := (io.slots i).frame fun p hp => (slots i p hp).symm
  obtain ⟨nb,planB⟩ := ProcessClock.handlerPlan pre ent hist lo fresh csel base
    (kernelHandler he) hr sel.kernel layout backed now.1 now.2
  refine Exists.elim (RunGuardCold.Cost.bindVariable
    ((pairClock hw b planB sel.root hm).history.map (Q := CallTick i w e sig b)
      fun _ _ _ _ _ h => .inr h)
    (S := Saved w e sig b j i) ?_) fun _ p => ⟨_,p⟩
  rintro t z ⟨spanP,le,⟨⟨res,receipt⟩,_⟩⟩
  have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c t z :=
    spanP.map fun _ _ _ _ _ h => .inr (.inr h.2)
  have secure : Span e sig (SlotModel.HighCert.KernelSecure (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) l c t z :=
    spanP.map fun _ _ _ _ _ h => NetRun.DenialVisit.ClockCall.Tick.secure h.1.1.plain
  have mxB : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR z.cpu.MXCSR :=
    RunGuardCold.mxcsrSpan spanP fun h => h.1.1.plain.1.1.2.2.2
  obtain ⟨hc,kc2,kept2,data2,v,out,rel,_⟩ := res
  obtain ⟨opc,osp,obx,or15,oax,ofr⟩ := out
  have rp := NanoTime.Sys.ClockRow.clockFinish entry.src call pre ent hist sel.ready kp dk
    fresh csel.frame body secure mxB hc kc2 kept2 data2 opc osp obx or15 ofr rel
  have value : (view z).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
    rw [rel.regs]
    exact oax
  have long : j+1+(c0+183) ≤ t := by omega
  refine ⟨14,((RandomRow.Replied.answerFramed he entry.here entry.src chk call rp long
    value).history.map (Q := CallTick i w e sig b) fun _ _ _ _ _ s => .inl (.inr s)).weaken ?_⟩
  rintro q d ⟨reply,len,pk,ures,keep⟩
  have ans := receipt reply len pk keep
  have saved : memLoad d.cpu.external (Direct.Schedule.procTF i + 112) 64 = (view z).regs[0] :=
    pk.post.answer.answer.words.result.read
  rw [saved] at ans
  exact ⟨m,_,pk.post.answer,pk.ready (by omega) ures,ans,reading⟩

end Kernel.Proofs.Direct.SlotModel.ClockRow
