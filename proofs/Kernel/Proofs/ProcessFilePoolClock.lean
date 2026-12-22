import Kernel.Proofs.ProcessFilePoolRouted
import Kernel.Proofs.ProcessOutsideClock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ClockRow (traceTicks slotsAt protected_outsideCall stack_sp ClockOut validOut invalidOut
  ClockTick strongPark)
open ProcessOutside.Clock (normal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.structureInstances false

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {i : Fin 16}
private theorem clockPaired {R : Resume.Post} {m : Nat} (hw : valid w) (base : PlatformState)
    (path : Resume.PlanCost e sig (ProcessOutside.Clock.Tick i w e sig) m k a R)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i) (hm : restricted w a.cpu.external) :
    Resume.PlanCost e sig (fun t x y o => ClockTick i w e sig t x y o ∧
      RunGuardCold.StrongParkTick w e sig base t x y o ∧ Frame SlotModel.SysSeek.ReadByte
        x.cpu.external y.cpu.external) m k a R := by
  have carried := SlotModel.SysTransition.costCarry
    (X := fun t x _ _ => x.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧ BootPair.ModelReplay w e sig t x)
    (H := fun _ x => restricted w x.cpu.external ∧ x.cpu.CR3 = c6iMetalLayout.slotPml4 i) path
    ⟨hm,root⟩ (fun _ hit cur => ⟨⟨cur.2,hit.1.1.1.modelReplay cur.1⟩,
      hit.1.1.1.retain cur.1,hit.1.1.1.root.trans cur.2⟩)
  refine (carried.weaken (S := R) fun post => post.1).map ?_
  rintro t x y obs _ ⟨hit,rt,model⟩
  have clk : ClockTick i w e sig t x y obs := ⟨normal hit,rt⟩
  exact ⟨clk,strongPark hw base clk model,ProcessOutside.Clock.frame hw hit⟩
end

theorem clockRow (schedule : AnswerSchedule) : Row (fun r => r = 32) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t entry call nr cov part _
  obtain ⟨l,jl,hl,before,head,k,a,pre,ent,hist,sel,kp,dk,x,y,fresh,hd,mt⟩ :=
    routed (num := 32) call nr (by decide) part
  let c := traceWith e sig b l
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l c :=
    hist.map fun _ _ _ _ _ s => s.request.kernel
  have hm : restricted w c.cpu.external :=
    SlotModel.UserAlloc.Vm.restrictedSpan (model := b)
      ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
        (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked))
      entry.here.restricted
  have cv := (head.traced (b₀ := b) rfl entry.here.covered).1
  have now := head.fold (fun q v => v.stepNum = q ∧ v.tsc = e.clock.sample q)
    (traceTicks hb entry.here.inv.1) (fun _ _ _ _ prev move _ => move.clock prev.1 prev.2)
  have frClock : Frame SlotModel.NanoTime.Sys.clockBytes (traceWith e sig b (j+1)).cpu.external
      c.cpu.external :=
    head.fold (fun _ z => Frame SlotModel.NanoTime.Sys.clockBytes
        (traceWith e sig b (j+1)).cpu.external z.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (s.frame.mono fun _ hp => .inr (.inl hp))
  have cal := entry.calibrated.frame jl frClock
  have nz : Direct.NanoTime.mhz (view c).ram ≠ 0 := by
    change Direct.NanoTime.mhz c.cpu.external ≠ 0
    rw [cal.rate]
    decide
  have res0 := entry.src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have hr : SlotModel.HighCert.Ready w e c := SlotModel.HighCert.Ready.ofImage sel.ready sel.image dma
  have csel := SlotModel.NanoTime.Sys.selected fresh.toCaller Direct.NanoTime.Sys.dispatchStack
    (stack_sp fresh) hd mt
  have slots := slotsAt hw fresh steps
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
  have image : UserState.Image y.ram :=
    ent.selected.image.frame (fresh.frame.mono fun _ hp => protected_outsideCall hp)
  have backed : UserRun.SlotBacked y.ram i := (io.slots i).frame fun p hp => (slots i p hp).symm
  have cont : ∀ {nb : Nat}, Resume.PlanCost e sig (ProcessOutside.Clock.Tick i w e sig) nb l c
      (fun _ d => SlotModel.HighCert.KernelResult (fun _ => False) w e c (ClockOut y) d) →
      Keeps (traceWith e sig b) (j+1) t := by
    intro nb planB fd o inode held
    have plan := clockPaired hw b planB sel.root hm
    obtain ⟨r,d,lo,hi,path,atD,hc,kc2,kept2,data2,z,out,rel,_⟩ :=
      ProcessSwitch.byUser plan (fun hit => hit.2.1.1.2.2.2.2.1.priv) rfl cv hl part.user
    subst d
    have mid : Keeps (traceWith e sig b) l r := by
      obtain ⟨_,_,ticks⟩ := path.traced rfl cv
      exact keepsOfFrames fun q low high => (ticks q low high).2.2.mono fun _ hp =>
        .inl (tableBytes hp)
    have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c r (traceWith e sig b r) :=
      path.map fun _ _ _ _ _ h => .inr (.inr h.2.1)
    have secureB : Span e sig (SlotModel.HighCert.KernelSecure (fun _ => False)
        (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) l c r (traceWith e sig b r) :=
      path.map fun _ _ _ _ _ h => NetRun.DenialVisit.ClockCall.Tick.secure h.1.1.plain
    have mxB := RunGuardCold.mxcsrSpan path fun h => h.1.1.plain.1.1.2.2.2
    obtain ⟨opc,osp,obx,or15,oax,ofr⟩ := out
    have rp := SlotModel.NanoTime.Sys.ClockRow.clockFinish entry.src call pre ent hist sel.ready kp dk
      fresh csel.frame body secureB mxB hc kc2 kept2 data2 opc osp obx or15 ofr rel
    have value : (view (traceWith e sig b r)).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
      rw [rel.regs]
      exact oax
    have ne : l ≠ r := by
      intro eq
      have first := csel.pc
      rw [eq,rp.reply.pc] at first
      contradiction
    have reply : Keeps (traceWith e sig b) r t := nonblocking schedule entry call (ProcessOutside.widenWrite entry call rp)
      value (by omega) hi cov part
    exact before.trans (Keeps.trans mid reply (by omega)) jl held
  intro fd ob node held
  by_cases valid : (SlotModel.NanoTime.Sys.selector y).toNat ≤ 1
  · obtain ⟨nb,planb⟩ :=
      Kernel.Proofs.OutsideClock.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow.clockHandlerPhysS
        (C := i ≠ 0) (J := SlotModel.UserCopy.Bulk.slotStores true i) (b₀ := b) (i := l)
        hw (SlotModel.kernelHandler call.env) hr sel.kernel
        (SlotModel.UserCopy.Bulk.slotStores.protects hw true i)
        Direct.NanoTime.Sys.dispatchStack (stack_sp fresh) csel slots valid nz layout image backed
        (by decide) id rfl cv now.1 now.2
        (fun _ _ _ _ _ _ hj => SlotModel.Borrow.Poll.journal_slotStores hj)
    exact cont (planb.weaken fun ⟨_,_,_,_,hc,sc,kc,dc,z,out,rel,st⟩ =>
      ⟨hc,sc,kc,dc,z,validOut fresh out,rel,st⟩) held
  have bad : 1 < (view c).regs[6].toNat := by
    rw [csel.id]
    omega
  have stk : Inside Inputs (view c).regs[4] 8 := by
    rw [csel.sp]
    exact Direct.NanoTime.Sys.dispatchStack.read 64 (by decide)
  have fetch : memLoad (view c).ram (view c).regs[4] 64 = 0x200cae := by
    rw [csel.sp]
    exact csel.word
  exact cont ((Kernel.Proofs.OutsideClock.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow.invalidPhysS
    (C := i ≠ 0) (J := SlotModel.UserCopy.Bulk.slotStores true i) (i := l)
    (SlotModel.kernelHandler call.env) hr sel.kernel
    (SlotModel.UserCopy.Bulk.slotStores.protects hw true i) csel.pc bad stk (by decide)
    fetch).weaken fun ⟨hc,sc,kc,dc,z,out,rel,st⟩ => ⟨hc,sc,kc,dc,z,invalidOut csel out,rel,st⟩) held

end Kernel.Proofs.Direct.ProcessFilePool
