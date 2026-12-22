import Kernel.Proofs.FamilyVmPhysGrowEntry
import Kernel.Proofs.FamilyVmPhysTick
import Kernel.Proofs.FamilyVmGrowFinish
import Kernel.Proofs.VisitWriteFreshAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr field_nat role_inside)
open Kernel.Proofs.Direct.UserAlloc (kept brkArea BrkBounds brkStart brkCur)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule raxCell stateCell state_field rax_nat Reply)
open SlotModel.UserAlloc.Brk (allowed grows)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x u y : View}

structure GrowReturned (s : Fin 16) (u y z : View) : Prop where
  reply : Reply s z
  outer : memLoad z.ram 0x123ff48 64 = 0x2070b2
  live : memLoad z.ram (stateCell s) 32 = 1
  value : z.regs[0] = u.regs[6]
  ram : z.ram = memStore y.ram (fieldAddr s 0x2f0) u.regs[6]

theorem pgrowReturnJ (r : Started s 18 x u) (h : GrowAt s u y) (g : GrowInv s u y.ram) :
    PRun s 10 y (GrowReturned s u y) := by
  have sl := s.isLt
  obtain ⟨bx,r12,r13,r14,r15,bp,ra⟩ := growWords g r.ret
  refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.growCommit h)).bind (m := 8) fun y1 c => ?_
  obtain ⟨pc1,sp1,ax1,_,_,_,_,_,_,ram1⟩ := c
  have past (a : Addr) (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
      memLoad y1.ram a 64 = memLoad y.ram a 64 := by
    rw [ram1]
    exact pastField a lo hi _
  refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.growRestore (s := s) (u := u) pc1 sp1
    ((past _ (by decide) (by decide)).trans bx) ((past _ (by decide) (by decide)).trans r12)
    ((past _ (by decide) (by decide)).trans r13) ((past _ (by decide) (by decide)).trans r14)
    ((past _ (by decide) (by decide)).trans r15) ((past _ (by decide) (by decide)).trans bp)
    ((past _ (by decide) (by decide)).trans ra))).weaken fun y2 ret => ?_
  have outer : memLoad y2.ram 0x123ff48 64 = 0x2070b2 := by
    rw [ret.ram,past _ (by decide) (by decide)]
    refine (g.frame.load ⟨by decide,by decide,fun q lo hi => ?_⟩).trans r.dispatch.outer
    simp only [BitVec.reduceToNat] at lo hi
    exact ⟨kept.caller s (by unfold Window; omega),stackInput (by omega) (by omega)⟩
  have live : memLoad y2.ram (stateCell s) 32 = 1 := by
    have p1 := field_nat s (off := 688) (by decide)
    have p2 := field_nat s (off := 0x2f0) (by decide)
    rw [ret.ram,ram1,state_field,read_past _ _ _ _ _ ⟨by omega,by omega,by omega⟩]
    refine (g.frame.load ?_).trans (by rw [← state_field]; exact r.dispatch.live)
    refine ⟨by omega,by omega,fun q lo hi => ⟨kept.role s ?_,?_⟩⟩
    · exact (role_inside s (off := 688) (by decide) (by decide)).2.2 q lo hi
    · apply FsRun.Records.input
      unfold FsRun.Records
      omega
  exact ⟨⟨ret.pc,ret.sp,ret.bx.trans r.dispatch.bx,ret.r15.trans r.dispatch.index⟩,outer,live,
    ret.value.trans ax1,ret.ram.trans ram1⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem growPostedOf {z t : View} {m : Ram} (h : GrowReturned s u y z) (g : GrowInv s u y.ram)
    (sched : AtSchedule t) (fr : Frame Inputs z.ram m)
    (eq : t.ram = memStore m (raxCell s) u.regs[6]) : GrowPosted s u u.regs[6] t := by
  have store : Frame (offResult s) m t.ram := eq.symm ▸ storeResult s m u.regs[6]
  have f2 : Frame (kept s) y.ram z.ram := by
    rw [h.ram]
    exact brkStore s y.ram u.regs[6]
  have p0 := field_nat s (off := 0x2e8) (by decide)
  have p1 := field_nat s (off := 0x2f0) (by decide)
  have inp (off : Nat) (lo : 0x2e8 ≤ off) (hi : off ≤ 0x2f0) : Inside Inputs (fieldAddr s off) 8 := by
    have pos := field_nat s (off := off) (by omega)
    exact ⟨by omega,by omega,fun q l v => FsRun.Records.input (by unfold FsRun.Records; omega)⟩
  refine ⟨sched,?_,?_,?_,?_⟩
  · rw [eq]
    exact WordAt.write _ _ _
  · exact (g.frame.mono fun _ h => ⟨h.1,h.2.2⟩).trans
      ((f2.mono fun _ h => h.1).trans ((fr.mono fun _ h => h.2.2).trans (store.mono fun _ h => h.2.1)))
  · have st : brkStart t.ram s = brkStart z.ram s :=
      (store.load (brkOffResult s 0x2e8 (by decide) (by decide))).trans (fr.load (inp 0x2e8 (by decide) (by decide)))
    rw [st,h.ram,startStore]
    exact g.brk.load ⟨by omega,by omega,fun q lo hi => by unfold brkArea Window; omega⟩
  · have cu : brkCur t.ram s = brkCur z.ram s :=
      (store.load (brkOffResult s 0x2f0 (by decide) (by decide))).trans (fr.load (inp 0x2f0 (by decide) (by decide)))
    rw [cu,h.ram]
    exact word64_at _ _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem curTables (s : Fin 16) (m : Ram) (v : Addr) :
    Frame BootPT.area m (memStore m (fieldAddr s 0x2f0) v) := by
  have pos := field_nat s (off := 0x2f0) (by decide)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold BootPT.area at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem raxTables (s : Fin 16) (m : Ram) (v : Addr) :
    Frame BootPT.area m (memStore m (raxCell s) v) := by
  have ra := rax_nat s
  exact (storeResult s m v).mono fun p hp => by unfold offResult Window; unfold BootPT.area at hp; omega

theorem pgrowBody (he : EnvValid c6iMetalLayout e) (hw : valid w) (sel : Selected w e s b)
    (r : Started s 18 x u) (mt0 : Matches u (view b)) (a : Arena s x.ram)
    (bb : BrkBounds x.ram s) (g : grows s (argView x))
    (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external) :
    ∃ m, Resume.PlanCost e sig (PGrowTick w e sig model s) m k b (fun l d =>
      Span e sig (PGrowTick w e sig model s) k b l d ∧ k + 24 ≤ l ∧ Selected w e s d ∧ Kept b d ∧
        DataKept b d ∧ FlowCert.DmaBacked d.cpu.external ∧ allowed s u ∧
        ∃ z, GrowPosted s u u.regs[6] z ∧ Matches z (view d)) := by
  obtain ⟨m,plan⟩ := pgrowEntry (model := model) (k := k) (sig := sig) he hw sel r mt0 a bb g dma mem
  obtain ⟨m2,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
      Span e sig (PGrowTick w e sig model s) k b l d ∧ k + 24 ≤ l ∧ Selected w e s d ∧ Kept b d ∧
        DataKept b d ∧ FlowCert.DmaBacked d.cpu.external ∧ allowed s u ∧
        ∃ z, GrowPosted s u u.regs[6] z ∧ Matches z (view d)) plan (fun {l c} post => by
    obtain ⟨ok,span,len,selc,kc,dc,dmac,_,gc,atc⟩ := post
    have nb : u.regs[6] ≠ KernelObjects.Dispatch.kBlock := by
      have hi := ok.2
      rw [Ne,addr_eq]
      change ¬ u.regs[6].toNat = 0x4000000000000000
      omega
    have fin := prunKept (k := l) (sig := sig) he selc (Matches.refl _) (pgrowReturnJ r atc gc)
      (fun z c' q mt ready => imageVia selc.image (by
        have t := matchTables mt
        rw [q.ram] at t
        exact (curTables s _ _).trans t) ready)
    obtain ⟨m3,total3⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
        Span e sig (PGrowTick w e sig model s) k b l d ∧ k + 24 ≤ l ∧ Selected w e s d ∧ Kept b d ∧
          DataKept b d ∧ FlowCert.DmaBacked d.cpu.external ∧ allowed s u ∧
          ∃ z, GrowPosted s u u.regs[6] z ∧ Matches z (view d))
      (fin.map (Q := PGrowTick w e sig model s) fun _ _ _ _ _ h => .inl h) (fun {l3 c3} post3 => by
        obtain ⟨log3,len3,sel3,k3,d3,y2,ret,mt3⟩ := post3
        have rep : Reply s (view c3) :=
          ⟨mt3.pc.trans ret.reply.pc,by rw [mt3.regs]; exact ret.reply.sp,
            by rw [mt3.regs]; exact ret.reply.bx,by rw [mt3.regs]; exact ret.reply.stride⟩
        have top : memLoad (view c3).ram 0x123ff48 64 = 0x2070b2 :=
          (mt3.mem.load ⟨by decide,by decide,fun q lo hi => by
            simp only [BitVec.reduceToNat] at lo hi
            exact stackInput (by omega) (by omega)⟩).trans ret.outer
        have ready : memLoad (view c3).ram (stateCell s) 32 = 1 := by
          have p1 := field_nat s (off := 688) (by decide)
          refine (mt3.mem.load ?_).trans ret.live
          rw [state_field]
          exact ⟨by omega,by omega,fun q lo hi => FsRun.Records.input (by unfold FsRun.Records; omega)⟩
        have v0 : (view c3).regs[0] = u.regs[6] := by rw [mt3.regs]; exact ret.value
        have value : (view c3).regs[0] ≠ KernelObjects.Dispatch.kBlock := by rw [v0]; exact nb
        have reply := RunGuardCold.Fresh.VisitWrite.replyPlan (sig := sig) (l := l3) he rep top ready value
          sel3.ready sel3.kernel
        refine ⟨14,(reply.history.map (Q := PGrowTick w e sig model s)
          fun _ _ _ _ _ h => .inr (.inl h)).weaken ?_⟩
        rintro l' d ⟨rlog,rlen,_,_,rd,kcd,kp,dk,t,atS,tram,mtd⟩
        have path := rlog.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ h => (histVm (model := c3) h).step.1
        have tbl : Frame BootPT.area c3.cpu.external d.cpu.external := by
          have st : Frame BootPT.area (view c3).ram t.ram := by
            rw [tram]
            exact raxTables s _ _
          exact st.trans (matchTables mtd)
        have seld : Selected w e s d :=
          ⟨rd,kcd,sel3.system.transfer kp.regs,rd.image sel3.image tbl,kp.root.trans sel3.root,
            ReloadEvent.memory path sel3.ready rd kp sel3.memory,by rw [dk.debugctl]; exact sel3.off⟩
        have dma3 := pdmaSpan log3 dmac
        have dmad : FlowCert.DmaBacked d.cpu.external :=
          dmaSpan (model := c3) (rlog.map fun _ _ _ _ _ h => histVm (model := c3) h) dma3
        rw [v0] at tram
        have posted := growPostedOf ret gc atS mt3.mem tram
        exact ⟨span.trans ((log3.map fun _ _ _ _ _ h => .inl h).trans
            (rlog.map fun _ _ _ _ _ h => .inr (.inl h))),by omega,seld,
          kc.trans (k3.trans kp),dc.trans (d3.trans dk),dmad,ok,t,posted,mtd⟩)
    exact ⟨_,total3⟩)
  exact ⟨_,total⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
