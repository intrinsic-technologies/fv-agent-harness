import Kernel.Proofs.ProcessSwitchServiceNetJournal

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
open ProcessSwitch.ServiceNet (clockTick prefixSlot address)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {ip p : Addr} {j n : Nat}

theorem clockBeforeChange (entry : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 32)
    (reg : (c6iMetalLayout.slotRange 0).contains p)
    (out : ¬ ProcessView.Buffer (traceWith e sig b j) 0
      (regRsi (traceWith e sig b j).cpu).toNat 16 p) :
    ∃ m, Resume.PlanCost e sig (fun _ u v _ => peek v.cpu.external p = peek u.cpu.external p)
      m (j+1) (traceWith e sig b (j+1)) (AnswerStop w e sig b j 0) := by
  let keep : Check := fun _ u v _ => peek v.cpu.external p = peek u.cpu.external p
  let J := fun q v => SlotModel.UserCopy.Bulk.slotStores true 0 q v ∧ q ≠ p
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have he := call.env
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨c0,plan1⟩ := entryPlan call nr
  have mem0 : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted hb).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (plan1.history.map (Q := keep)
      fun _ _ _ _ _ s => prefixSlot hw s 0 p reg)
    (S := AnswerStop w e sig b j 0) (by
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
    have backed : UserRun.SlotBacked y.ram 0 := (io.slots 0).frame fun q hp => (slots 0 q hp).symm
    have safe : HighCert.Protects w J :=
      fun q v wr => SlotModel.UserCopy.Bulk.slotStores.protects hw true 0 q v wr.1
    have cont : ∀ {nb : Nat}, Resume.PlanCost e sig
        (PhysTickS ((0 : Fin 16) ≠ 0) J w e sig) nb l c
        (fun _ d => HighCert.KernelResult (fun _ => False) w e c (ClockOut y) d) →
        ∃ m2, Resume.PlanCost e sig keep m2 l c (AnswerStop w e sig b j 0) := by
      intro nb planB
      have carried := SysTransition.costCarry
        (X := fun t u _ _ => u.cpu.CR3 = c6iMetalLayout.slotPml4 0 ∧ BootPair.ModelReplay w e sig t u)
        (H := fun _ u => restricted w u.cpu.external ∧ u.cpu.CR3 = c6iMetalLayout.slotPml4 0) planB
        ⟨hm,sel.root⟩ (fun _ hit cur => ⟨⟨cur.2,hit.1.1.1.modelReplay cur.1⟩,
          hit.1.1.1.retain cur.1,hit.1.1.1.root.trans cur.2⟩)
      have paired := carried.map (Q := fun t u v obs =>
          ClockTick 0 w e sig t u v obs ∧ StrongParkTick w e sig b t u v obs ∧ keep t u v obs)
        (by
          rintro t u v obs _ ⟨hit,rt,model⟩
          have wide := clockTick (J := J) hw reg (fun _ _ h => h.1) (fun _ h => h.2 rfl) hit
          exact ⟨⟨wide.1,rt⟩,strongPark hw b ⟨wide.1,rt⟩ model,wide.2⟩)
      refine ⟨nb+14,(paired.history.map (Q := keep) fun _ _ _ _ _ h => h.2.2).bind (m := 14) ?_⟩
      rintro l2 c2 ⟨spanP,le,⟨res,_⟩⟩
      have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c l2 c2 :=
        spanP.map fun _ _ _ _ _ h => .inr (.inr h.2.1)
      have secure : Span e sig (SlotModel.HighCert.KernelSecure (fun _ => False)
          (SlotModel.UserCopy.Bulk.slotStores true 0) w e sig) l c l2 c2 :=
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
      have long : j+1+(c0+183) ≤ l2 := by omega
      refine ((RandomRow.Replied.answerFramed he entry.here entry.src chk call rp long value).map
        (Q := keep) fun _ _ _ _ _ s => prefixSlot hw (.inr s) 0 p reg).weaken ?_
      rintro _ _ ⟨pk,ures,_⟩
      exact ⟨_,pk.ready (by omega) ures⟩
    by_cases valid : (NanoTime.Sys.selector y).toNat ≤ 1
    · obtain ⟨nb,planb⟩ := NanoTime.Sys.ClockRow.clockHandlerPhysS (C := (0 : Fin 16) ≠ 0)
        (J := J) (b₀ := b) hw (kernelHandler he) hr
        sel.kernel safe
        Direct.NanoTime.Sys.dispatchStack (stack_sp fresh) csel slots valid nz layout image backed
        (by decide) id atL cv now.1 now.2
        (by
          intro t d event request q v log
          refine ⟨SlotModel.Borrow.Poll.journal_slotStores log,?_⟩
          intro eq
          subst q
          obtain ⟨off,bound,hit,_⟩ := request.log log
          obtain ⟨_,_,dst,_⟩ := fresh.user _ ent.origin.regs
          rw [show NanoTime.Sys.destination y = _ from dst] at hit
          have pages := (ent.frame.mono (Q := BootPT.area) fun _ h => Direct.Inputs.tables h).trans
            fresh.tables
          exact out ⟨off,bound,address (image.slots 0) pages hit⟩)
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
      exact cont ((NanoTime.Sys.ClockRow.invalidPhysS (C := (0 : Fin 16) ≠ 0)
        (J := J) (i := l) (kernelHandler he) hr sel.kernel
        safe csel.pc bad stk (by decide)
        fetch).weaken fun ⟨hc,sc,kc,dc,z,out,rel,st⟩ => ⟨hc,sc,kc,dc,z,invalidOut csel out,rel,st⟩))
  exact ⟨_,plan⟩

end Kernel.Proofs.Direct.SlotModel.ClockRow
