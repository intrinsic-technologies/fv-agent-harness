import Kernel.Proofs.FamilyVmPhysMmapEarly
import Kernel.Proofs.FamilyVmPhysMapVisit
import Kernel.Proofs.FamilyVmPhysGrowFinish
import Kernel.Proofs.FamilyVmMmapSmallRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr field_nat role_inside)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat kept brkArea)
open Kernel.Proofs.Direct.UserMap (MapCaller current)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule raxCell stateCell state_field rax_nat Reply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def PMmapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) : Check := fun t a d o =>
  PLogR w e sig t a d o ∨ PHist w e sig t a d o ∨ (∃ va, Selected.MapPhysTickS w e sig model s va t a d o) ∨
    ∃ i m, Selected.MapHugePhysTickS w e sig model s i m t a d o

section
variable {s : Fin 16} {u y z : View} {i stop : Nat}

theorem pfixedRangeJ (h : MmapPro u y) (c : FixedCall u y.ram z) (a : Arena s u.ram)
    (procE : u.regs[7] = Direct.ProcessRun.entryAddr s) (le : i ≤ stop) (hi : stop ≤ 16384)
    (va : u.regs[6] = cursor4K i) (finish : Direct.UserAlloc.pageUp u.regs[2] + u.regs[6] = cursor4K stop) :
    PRRun s (plain4K s i stop u.ram + if current u.ram s then 2 else 0) z
      (RangeDone s 0x123fea8 0x20b7b3 z) := by
  have fz : Frame (fun p => ¬ Window 0x123fe18 256 p) u.ram z.ram := by
    refine h.frame.trans ?_
    rw [c.ram]
    exact pushScratch _ _
  have az : Arena s z.ram := a.scratch fz
  have arg : RangeCall s 0x123fea8 0x20b7b3 z := by
    refine ⟨c.proc.trans procE,az.layout,⟨by decide,by decide⟩,by rw [c.sp]; decide,?_,by decide,az.root⟩
    rw [c.ram]
    exact word64_at _ _ _
  have run := prangeJ arg (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.user_unmap_range arg le hi c.pc
    (c.va.trans va) (by rw [c.size,c.va]; exact finish))
  rw [cost4K_eq arg.room le hi fz,scratch_current fz] at run
  exact run

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {j stop k : Nat} {b : PlatformState}

def PSmallNext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) (u : View) (Q : View → Prop) (k : Nat) (b : PlatformState) : Resume.Post := fun l c =>
  Span e sig (PMmapTick w e sig model s) k b l c ∧ k ≤ l ∧ Selected w e s c ∧ Kept b c ∧
    DataKept b c ∧ FlowCert.DmaBacked c.cpu.external ∧ restricted w c.cpu.external ∧
    FixInv s u c.cpu.external ∧ ∃ z, Q z ∧ Matches z (view c)

theorem psmallMap {Q : View → Prop} {n : Nat} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (procE : u.regs[7] = entryAddr s) (hj : j < 16384)
    (head : SmallHead u j stop (view b)) (g : FixInv s u b.cpu.external)
    (sel : Selected w e s b) (dma : FlowCert.DmaBacked b.cpu.external)
    (mem : restricted w b.cpu.external)
    (back : ∀ {y : View}, y.pc = 0x20b7dc → y.regs[0] = 0 → y.regs[4] = 0x123fec0 →
      y.regs[5] = 0x123ff10 → y.regs[3] = cursor4K j → y.regs[13] = cursor4K stop →
      y.regs[14] = u.regs[6] → Registry.PC.PhysicalJournal.Cert n y (fun z => Q z ∧ z.ram = y.ram)) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b (PSmallNext w e sig model s u Q k b) := by
  have seg := prunSel (k := k) (sig := sig) he sel
    (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.smallCall head))
    (fun z c q mt ready => imageVia sel.image ((pushTables _ (0x20b7dc : Addr)).trans (by
      have t := matchTables mt
      rw [q.ram] at t
      exact t)) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PSmallNext w e sig model s u Q k b)
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l c} post => by
      obtain ⟨log1,len1,selc,kc,dc,z,q,mt⟩ := post
      have memc := prestrictedSpan log1 mem
      have dmac := pdmaSpan log1 dma
      have fc : Frame Inputs (memStore b.cpu.external 0x123feb8 (0x20b7dc : Addr)) c.cpu.external := by
        have t := mt.mem
        rw [q.ram] at t
        exact t
      have gc : FixInv s u c.cpu.external :=
        (g.low ((pushFrame _ _).mono fun _ h hw => h (by unfold Window at hw ⊢; omega))).transfer fc
      have caller : MapCaller s (cursor4K j) 0x123feb8 0x20b7dc (view c) := by
        refine ⟨⟨⟨?_,?_,by decide,by decide,?_,by decide,gc.layout,selc.image.slots s⟩,?_,?_,by decide,
          selc.memory.slots s⟩,SlotModel.UserAlloc.smallCursor hj,?_⟩
        · rw [mt.regs]; exact q.va
        · rw [mt.regs]; exact q.sp
        · exact (fc.load (stackInside (by decide) (by decide))).trans (word64_at _ _ _)
        · rw [mt.pc]; exact q.pc
        · rw [mt.regs,q.di]; exact g.words.proc.trans procE
        · rw [cursor4K_nat (by omega)]; omega
      have map := selc.mapCheckedPhysS (model := model) (k := l) (sig := sig) he dmac caller memc
      obtain ⟨m2,total2⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PSmallNext w e sig model s u Q k b)
        (map.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inr (.inr (.inl ⟨_,h⟩))) (fun {l2 d} post2 => by
          obtain ⟨span2,len2,memd,_,_,_,seld,dmad,kd,dd,live⟩ := post2
          have gd : FixInv s u d.cpu.external := gc.mapped hw hj live.frame live.layout
          have keep (r : Nat) (hr : r < 32) (no : r ∉ [0,1,2,4,6,7,8]) : (view d).regs[r] = z.regs[r] := by
            rw [live.regs r hr no,mt.regs]
          have cert := back live.pc live.result (by rw [live.sp]; decide)
            ((keep 5 (by decide) (by decide)).trans q.bp) ((keep 3 (by decide) (by decide)).trans q.bx)
            ((keep 13 (by decide) (by decide)).trans q.r13) ((keep 14 (by decide) (by decide)).trans q.r14)
          have seg3 := prunSel (k := l2) (sig := sig) he seld (PRun.cert s cert)
            (fun z' c' q' mt' ready => imageVia seld.image (by
              have t := matchTables mt'
              rw [q'.2] at t
              exact t) ready)
          refine ⟨_,(seg3.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)).weaken ?_⟩
          rintro l3 c3 ⟨log3,len3,sel3,k3,d3,z3,q3,mt3⟩
          have f3 : Frame Inputs d.cpu.external c3.cpu.external := by
            have t := mt3.mem
            rw [q3.2] at t
            exact t
          exact ⟨((log1.map fun _ _ _ _ _ h => .inl (.inl h)).trans
              ((span2.map fun _ _ _ _ _ h => .inr (.inr (.inl ⟨_,h⟩))).trans (log3.map fun _ _ _ _ _ h => .inl (.inl h)))),
            by omega,sel3,kc.trans (kd.trans k3),dc.trans (dd.trans d3),pdmaSpan log3 dmad,
            prestrictedSpan log3 memd,gd.transfer f3,z3,q3.1,mt3⟩)
      exact ⟨_,total2⟩)
  exact ⟨_,total⟩

theorem psmallLoop (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (procE : u.regs[7] = entryAddr s) (hs : stop ≤ 16384) :
    ∀ (r j : Nat) {k : Nat} {b : PlatformState}, stop = j + 1 + r →
      SmallHead u j stop (view b) → FixInv s u b.cpu.external → Selected w e s b →
      FlowCert.DmaBacked b.cpu.external → restricted w b.cpu.external →
      ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b
        (PSmallNext w e sig model s u (SmallExit u) k b) := by
  intro r
  induction r with
  | zero =>
    intro j k b eq head g sel dma mem
    exact psmallMap he hw procE (by omega) head g sel dma mem
      (fun pc ax h4 _ hb h13 h14 => Registry.PC.PhysicalJournal.Checked.Vm.smallLeave pc ax h4 hb h13 h14
        (by omega) hs (by omega))
  | succ r ih =>
    intro j k b eq head g sel dma mem
    obtain ⟨m1,first⟩ := psmallMap (model := model) (k := k) (sig := sig) (Q := SmallHead u (j+1) stop)
      he hw procE (by omega) head g sel dma mem
      (fun pc ax h4 h5 hb h13 h14 => Registry.PC.PhysicalJournal.Checked.Vm.smallNext pc ax h4 h5 hb h13 h14
        (by omega) hs)
    obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed
      (S := fun _ => PSmallNext w e sig model s u (SmallExit u) k b) first (fun {l c} post => by
        obtain ⟨span1,len1,selc,kc,dc,dmac,memc,gc,z,hz,mt⟩ := post
        obtain ⟨m2,rest⟩ := ih (j+1) (k := l) (b := c) (by omega) (hz.matches mt) gc selc dmac memc
        refine ⟨m2,rest.weaken ?_⟩
        rintro l2 d ⟨span2,len2,seld,kd,dd,dmad,memd,gd,z2,q2,mt2⟩
        exact ⟨span1.trans span2,by omega,seld,kc.trans kd,dc.trans dd,dmad,memd,gd,z2,q2,mt2⟩)
    exact ⟨_,total⟩

end

section
variable {s : Fin 16} {x u y : View}

structure MmapReturned (s : Fin 16) (u y z : View) : Prop where
  reply : Reply s z
  outer : memLoad z.ram 0x123ff48 64 = 0x2070b2
  live : memLoad z.ram (stateCell s) 32 = 1
  value : z.regs[0] = u.regs[6]
  ram : z.ram = y.ram

theorem pmmapReturnJ (r : Started s 19 x u) (h : SmallExit u y) (g : FixInv s u y.ram) :
    PRun s 8 y (MmapReturned s u y) := by
  have sl := s.isLt
  refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.mmapEpilogueW h.pc h.sp h.value g.words)).weaken
    fun y2 ep => ?_
  obtain ⟨pc2,sp2,v2,bx2,_,_,_,_,r152,ram2⟩ := ep
  have outer : memLoad y2.ram 0x123ff48 64 = 0x2070b2 := by
    rw [ram2]
    refine (g.frame.load ⟨by decide,by decide,fun q lo hi => ?_⟩).trans r.dispatch.outer
    simp only [BitVec.reduceToNat] at lo hi
    exact ⟨kept.caller s (by unfold Window; omega),stackInput (by omega) (by omega)⟩
  have live : memLoad y2.ram (stateCell s) 32 = 1 := by
    have p1 := field_nat s (off := 688) (by decide)
    rw [ram2,state_field]
    refine (g.frame.load ?_).trans (by rw [← state_field]; exact r.dispatch.live)
    refine ⟨by omega,by omega,fun q lo hi => ⟨kept.role s ?_,?_⟩⟩
    · exact (role_inside s (off := 688) (by decide) (by decide)).2.2 q lo hi
    · apply FsRun.Records.input
      unfold FsRun.Records
      omega
  exact ⟨⟨pc2,sp2,bx2.trans r.dispatch.bx,r152.trans r.dispatch.index⟩,outer,live,v2,ram2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem mmapPostedOf {z t : View} {m : Ram} (h : MmapReturned s u y z) (g : FixInv s u y.ram)
    (sched : AtSchedule t) (fr : Frame Inputs z.ram m)
    (eq : t.ram = memStore m (raxCell s) u.regs[6]) : MmapPosted s u u.regs[6] t := by
  have store : Frame (offResult s) m t.ram := eq.symm ▸ storeResult s m u.regs[6]
  have gz : FixInv s u z.ram := by
    rw [h.ram]
    exact g
  have ra := rax_nat s
  have sl := s.isLt
  refine ⟨sched,?_,?_,?_⟩
  · rw [eq]
    exact WordAt.write _ _ _
  · exact (gz.frame.mono fun _ h => ⟨h.1,h.2.2⟩).trans ((fr.mono fun _ h => h.2.2).trans
      (store.mono fun _ h => h.2.1))
  · exact gz.brk.trans ((fr.mono fun _ h => brkAreaInput h).trans
      (store.mono fun p hp => by unfold brkArea Window at hp; unfold offResult Window; omega))

end

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
