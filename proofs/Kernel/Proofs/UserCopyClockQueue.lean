import Kernel.Proofs.ProcessRingsFilesystem
import Kernel.Proofs.VisitClockQueue
import Kernel.Proofs.UserCopyClockPrefix
import Kernel.Proofs.UserCopyClockHandler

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
set_option maxHeartbeats 2500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

theorem clockTypedU (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 32) :
    ∃ m, 0 < m ∧ CopyGuard.TraceCost e sig b (CallTick i w e sig b) m (j+1) (traceWith e sig b (j+1))
      (Answered w e sig b j n i ip) := by
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have he := call.env
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨c0,plan1⟩ := CopyGuard.framedEntry call 183 (by rw [nr]; decide)
  have mem0 : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted hb).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨m,plan⟩ := CopyGuard.Caller.bindVariable (plan1.history.map (Q := CallTick i w e sig b)
      fun _ _ _ _ _ s => .inl s)
    (S := Answered w e sig b j n i ip) (by
    rintro l c ⟨spanE,_,active,k,a,pre,lo0,ent,hist,lo,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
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
    have cont : ∀ {nb : Nat}, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig
        (PhysTickS (i ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) nb l c
        (fun _ d => HighCert.KernelResult (fun _ => False) w e c (ClockOut y) d) →
        ∃ m2, CopyGuard.TraceCost e sig b (CallTick i w e sig b) m2 l c (Answered w e sig b j n i ip) := by
      intro nb planB
      obtain ⟨m2,plan2⟩ := CopyGuard.Caller.bindVariable
        ((CopyGuard.TraceCost.checked
            (Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.ClockRow.pairClock hw b planB sel.root hm)
            atL cv active (fun h => h.1.1.plain.1.1.1.priv.1)).history.map (Q := CallTick i w e sig b)
          fun _ _ _ _ _ h => .inr h)
        (S := Answered w e sig b j n i ip) (by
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
        have long : j+1+(c0+183) ≤ l2 := by omega
        have fJA : Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external a.cpu.external :=
          ent.frame.mono fun _ hp => RandomRow.filter_input hp
        have fAC : Frame (Window 0x62a9c0 22) a.cpu.external c.cpu.external :=
          (RunGuardCold.Fresh.toEntry fresh hd32 mt).mono fun _ hp =>
            ⟨RandomRow.filter_input hp,RandomRow.filter_outside i hp⟩
        have cy : Frame (Window 0x62a9c0 22) c.cpu.external y.ram := by
          intro p hp
          refine (csel.frame p ⟨RandomRow.filter_input hp,?_⟩).symm
          unfold Window at *
          rw [NanoTime.Sys.ClockRow.stack_nat]
          omega
        have fCC : Frame (Window 0x62a9c0 22) c.cpu.external c2.cpu.external :=
          (cy.trans (ofr.mono fun _ hp => NanoTime.Sys.ClockRow.low_intact (RandomRow.filter_input hp)
            (by unfold Window at hp; omega))).trans
            (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ (RandomRow.filter_input hp))
        obtain ⟨cv2,at2,_⟩ := spanP.traced atL cv
        have answer := Kernel.Proofs.CopyTimedReply.Kernel.Proofs.Direct.SlotModel.RandomRow.Replied.answerFramed
          he entry.here entry.src chk call rp long value
        refine ⟨14,((CopyGuard.TraceCost.away answer at2 cv2).history.map (Q := CallTick i w e sig b) fun _ _ _ _ _ s => .inl (.inr s)).weaken ?_⟩
        rintro l3 d ⟨reply,_,pk,ures,keep⟩
        have fCD : Frame (Window 0x62a9c0 22) c2.cpu.external d.cpu.external :=
          reply.fold (fun _ z => Frame (Window 0x62a9c0 22) c2.cpu.external z.cpu.external) (.refl _)
            fun _ _ _ _ prev _ s => prev.trans s.configFrame
        exact ⟨_,_,by omega,pk,ures,keep,((fJA.trans fAC).trans fCC).trans fCD⟩)
      exact ⟨nb+m2,plan2⟩
    by_cases valid : (NanoTime.Sys.selector y).toNat ≤ 1
    · obtain ⟨nb,planb⟩ := NanoTime.Sys.ClockRow.clockHandlerPhysU (C := i ≠ 0)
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
      exact cont ((NanoTime.Sys.ClockRow.invalidPhysU (u := i) (C := i ≠ 0)
        (J := SlotModel.UserCopy.Bulk.slotStores true i) (i := l) (kernelHandler he) hr sel.kernel
        (SlotModel.UserCopy.Bulk.slotStores.protects hw true i) csel.pc bad stk (by decide)
        fetch).weaken fun ⟨hc,sc,kc,dc,z,out,rel,st⟩ => ⟨hc,sc,kc,dc,z,invalidOut csel out,rel,st⟩))
  exact ⟨c0+183+m,by omega,plan⟩

theorem liftCallU {V : Resume.Post} {m : Nat} (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 32)
    (path : CopyGuard.TraceCost e sig b (CallTick i w e sig b) m (j+1) (traceWith e sig b (j+1)) V) :
    CopyGuard.TraceCost e sig b (PhysicalTick VisitInvariant w e sig b) m (j+1) (traceWith e sig b (j+1)) V := by
  have hb := entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered hb chk
    entry.here.covered entry.src.registered
  have db : DebugProtection w e sig b := fun actual atDb ent pre =>
    NetRun.debugDeliveryProtected hb actual atDb ent pre
  exact CopyGuard.passivePlan (P := CallTick i w e sig b) (H := VisitInvariant) hb entry.here.covered dev reg entry.balance entry.calibrated
    entry.current.1 path (fun {k a c obs} hit => by
      rcases hit with pre | ⟨_,sp⟩
      · have p := Prefix.passive (b := b) hb.1 pre
        exact ⟨p.2.1,p.1⟩
      · exact ⟨sp.strong,sp.1.2.2.2.2.1⟩) (fun {k} cov span edge hit => by
      rcases hit with pre | ⟨ct,sp⟩
      · exact prefixVisitEffects hb db edge pre
      · have t := ct.1.plain
        have fr := ClockCall.Tick.passive hb.1 t
        have roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
            (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inl (.inr hp)
        have pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
            (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inl hp)
        have clock : Frame NanoTime.Sys.clockBytes (traceWith e sig b k).cpu.external
            (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inr (.inl hp))
        have access : PassiveAccess e sig b k := by
          by_cases zero : i = 0
          · subst zero
            have o := call.start.origin
            have svc := (o.roles.active_service o.entered.2.1 o.runnable o.current).1
            have r0 := call.start.request svc
            rw [nr] at r0
            exact .request (callRequest hb r0 entry.here.covered span)
          · exact SysTransition.edgeAccess t.1.1.1.priv.1
              (HighCert.SlotEdgeK.protected hb rfl edge ct.1.slot zero)
        exact ⟨⟨SysTransition.receiveCopy_of_safe t.2,access,
            ClockCall.Tick.io hb.1 t (fun q v hq => SysTransition.slotStores_nic hb.1 q v hq),
            (fr.mono fun _ hp => .inr (.inr (.inr hp))),
            (SysTransition.NoRowChange.fileCopy hb.1 t.1.1.1
              (ClockCall.Tick.avoid t fun _ hp => ClockCall.park_keep hp)).actual⟩,clock,roles,pid,
          VisitInvariant.ordinary hb edge sp.1.2.2.2.2.1 sp.1.2.1 t.1.1.1.priv.2 roles pid clock⟩)

theorem _root_.Kernel.Proofs.Direct.CopyGuard.clockQueue : CopyGuard.QueueRow (fun r _ _ _ => r = 32) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip entry call ok cut
  have nr : regRax (traceWith e sig b j).cpu = 32 := BitVec.eq_of_toNat_eq (by simpa using ok)
  have ev := entry.backedVisit.forgetBacking
  have hw : valid w := ev.here.boot.1
  obtain ⟨m,pos,path⟩ := clockTypedU ev call nr
  refine ⟨m,pos,(liftCallU ev call nr (CopyGuard.Caller.PlanCost.history path)).history.weaken ?_⟩
  rintro l d ⟨span,_,typed,_,r,cost,cpos,pk,ures,keep,filter⟩
  have priv := pk.post.answer.selected.ready.core.priv
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec pk.post.runnable)
  have keepW : Frame (RunGuardCold.Fresh.FreshKeepW i) (traceWith e sig b j).cpu.external
      d.cpu.external := keep.mono fun _ hp => hp.1
  exact ⟨⟨r,pk.ready cpos ures⟩,
    transferHeld ev.src (by rw [nr]; decide) (ev.cut span).actual priv
      ((FreshKeep.guards keep).mono fun _ h => .inr h) (fun _ ne => FreshKeep.held keep ne),
    entry.freshLocal span priv run keepW filter,
    cut.fresh entry typed (fun hit => (CallTick.guarded hw hit).toQuietCpu) keepW⟩

end Kernel.Proofs.Direct.SlotModel.ClockRow
