import Kernel.Proofs.ProcessSetupExitReply
import Kernel.Proofs.VisitClockCallPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ClockRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Pick)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow (PhysTickS)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

theorem clockTables (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 32) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (CallTick i w e sig b) m (j+1) (traceWith e sig b (j+1))
      (ProcessSetup.Exit.Nonblocking w e sig b j i ip) := by
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have he := call.env
  obtain ⟨c0,plan1⟩ := entryPlan call nr
  have mem0 : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted hb).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (plan1.history.map (Q := CallTick i w e sig b)
      fun _ _ _ _ _ s => .inl s)
    (S := ProcessSetup.Exit.Nonblocking w e sig b j i ip) (by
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
    obtain ⟨cv,atL,_⟩ := spanE.traced (b₀ := b) rfl entry.here.covered
    have now := spanE.fold (fun q v => v.stepNum = q ∧ v.tsc = e.clock.sample q)
      (traceTicks hb entry.here.inv.1) (fun _ _ _ _ prev move _ => move.clock prev.1 prev.2)
    have frClock : Frame NanoTime.Sys.clockBytes (traceWith e sig b (j+1)).cpu.external
        c.cpu.external :=
      spanE.fold (fun _ z => Frame NanoTime.Sys.clockBytes
          (traceWith e sig b (j+1)).cpu.external z.cpu.external) (.refl _)
        fun _ _ _ _ prev _ s => prev.trans (s.frame.mono fun _ hp => .inr (.inl hp))
    have le1 : j+1 ≤ l := by omega
    have cal := entry.calibrated.frame le1 frClock
    have nz : Direct.NanoTime.mhz (view c).ram ≠ 0 := by
      change Direct.NanoTime.mhz c.cpu.external ≠ 0
      rw [cal.rate]
      decide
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
    have image : UserState.Image y.ram :=
      ent.selected.image.frame (fresh.frame.mono fun _ hp => protected_outsideCall hp)
    have backed : UserRun.SlotBacked y.ram i := (io.slots i).frame fun p hp => (slots i p hp).symm
    have cont : ∀ {nb : Nat}, Resume.PlanCost e sig
        (PhysTickS (i ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) nb l c
        (fun _ d => HighCert.KernelResult (fun _ => False) w e c (ClockOut y) d) →
        ∃ m2, Resume.PlanCost e sig (CallTick i w e sig b) m2 l c (ProcessSetup.Exit.Nonblocking w e sig b j i ip) := by
      intro nb planB
      refine ⟨nb,((pairClock hw b planB sel.root hm).history.map (Q := CallTick i w e sig b)
          fun _ _ _ _ _ h => .inr h).weaken ?_⟩
      rintro l2 c2 ⟨spanP,le,⟨res,_⟩⟩
      have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c l2 c2 :=
        spanP.map fun _ _ _ _ _ h => .inr (.inr h.2)
      have secure : Span e sig (SlotModel.HighCert.KernelSecure (fun _ => False)
          (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) l c l2 c2 :=
        spanP.map fun _ _ _ _ _ h => ClockCall.Tick.secure h.1.1.plain
      have mxB : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR c2.cpu.MXCSR :=
        RunGuardCold.mxcsrSpan spanP fun h => h.1.1.plain.1.1.2.2.2
      obtain ⟨hc,kc2,kept2,data2,z,out,rel,_⟩ := res
      obtain ⟨opc,osp,obx,or15,oax,ofr⟩ := out
      have rp := NanoTime.Sys.ClockRow.clockFinish entry.src call pre ent hist sel.ready kp dk
        fresh csel.frame body secure mxB hc kc2 kept2 data2 opc osp obx or15 ofr rel
      have value : (view c2).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
        rw [rel.regs]
        exact oax
      have fJA : Frame Direct.FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
        ent.frame.mono fun _ hp => hp.records.input
      have fAY : Frame Direct.FsRun.TableBytes a.cpu.external y.ram :=
        fresh.frame.mono fun _ hp => hp.call i
      have fYC : Frame Direct.FsRun.TableBytes y.ram c2.cpu.external :=
        (ofr.mono fun _ hp => NanoTime.Sys.ClockRow.records_intact hp.records).trans
          (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.records.input)
      exact ⟨rp,value,(fJA.trans fAY).trans fYC⟩
    by_cases valid : (NanoTime.Sys.selector y).toNat ≤ 1
    · obtain ⟨nb,planb⟩ := NanoTime.Sys.ClockRow.clockHandlerPhysS (C := i ≠ 0)
        (J := SlotModel.UserCopy.Bulk.slotStores true i) (b₀ := b) hw (kernelHandler he) hr
        sel.kernel (SlotModel.UserCopy.Bulk.slotStores.protects hw true i)
        Direct.NanoTime.Sys.dispatchStack (stack_sp fresh) csel slots valid nz layout image backed
        (by decide) id atL cv now.1 now.2
        (fun _ _ _ _ _ _ hj => SlotModel.Borrow.Poll.journal_slotStores hj)
      exact cont (planb.weaken fun ⟨_,_,_,_,hc,sc,kc,dc,z,out,rel,st⟩ =>
        ⟨hc,sc,kc,dc,z,validOut fresh out,rel,st⟩)
    · have bad : 1 < (view c).regs[6].toNat := by
        rw [csel.id]
        omega
      have stk : Inside Inputs (view c).regs[4] 8 := by
        rw [csel.sp]
        exact Direct.NanoTime.Sys.dispatchStack.read 64 (by decide)
      have fetch : memLoad (view c).ram (view c).regs[4] 64 = 0x200cae := by
        rw [csel.sp]
        exact csel.word
      exact cont ((NanoTime.Sys.ClockRow.invalidPhysS (C := i ≠ 0)
        (J := SlotModel.UserCopy.Bulk.slotStores true i) (i := l) (kernelHandler he) hr sel.kernel
        (SlotModel.UserCopy.Bulk.slotStores.protects hw true i) csel.pc bad stk (by decide)
        fetch).weaken fun ⟨hc,sc,kc,dc,z,out,rel,st⟩ => ⟨hc,sc,kc,dc,z,invalidOut csel out,rel,st⟩))
  exact ⟨c0+183+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ClockRow
