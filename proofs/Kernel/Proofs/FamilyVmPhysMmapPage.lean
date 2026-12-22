import Kernel.Proofs.FamilyVmPhysMmapFree
import Kernel.Proofs.FamilyVmMmapPageAlloc
import Kernel.Proofs.FamilyVmMmapPageMiss

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat cursor2M cursor2M_nat brkArea BrkBounds)
open Kernel.Proofs.Direct.UserMap (MapCaller count_nat layoutArea)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall MappedPost)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
open Kernel.Spec.PageTable (hugeBytes)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {k : Nat} {b : PlatformState} {m n : Ram}
  {t : Nat} {a d : PlatformState} {o : StepObs}

def PagePostP (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) (u : View) (Q : View → Prop) (k : Nat) (b : PlatformState) : Resume.Post := fun l c =>
  Span e sig (PMmapTick w e sig model s) k b l c ∧ k ≤ l ∧ Selected w e s c ∧ Kept b c ∧
    DataKept b c ∧ FlowCert.DmaBacked c.cpu.external ∧ restricted w c.cpu.external ∧
    PageInv s u c.cpu.external ∧ ∃ z, Q z ∧ Matches z (view c)

theorem PagePostP.trans {Q R : View → Prop} {l : Nat} {c : PlatformState}
    (p : PagePostP w e sig model s u Q k b l c) {l2 : Nat} {d : PlatformState}
    (q : PagePostP w e sig model s u R l c l2 d) : PagePostP w e sig model s u R k b l2 d := by
  obtain ⟨span1,len1,_,kc,dc,_,_,_,_⟩ := p
  obtain ⟨span2,len2,seld,kd,dd,dmad,memd,gd,z,hz,mt⟩ := q
  exact ⟨span1.trans span2,by omega,seld,kc.trans kd,dc.trans dd,dmad,memd,gd,z,hz,mt⟩

theorem pvmStepP {n : Nat} {Q : View → Prop} (he : EnvValid c6iMetalLayout e) (sel : Selected w e s b)
    (g : PageInv s u b.cpu.external) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external)
    (run : PRun s n (view b) (fun z => Q z ∧ z.ram = (view b).ram)) :
    Resume.PlanCost e sig (PMmapTick w e sig model s) n k b (PagePostP w e sig model s u Q k b) := by
  have seg := prunSel (k := k) (sig := sig) he sel run
    (fun z c q mt ready => imageVia sel.image (by
      have t := matchTables mt
      rw [q.2] at t
      exact t) ready)
  refine (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)).weaken ?_
  rintro l c ⟨log,len,selc,kc,dc,z,⟨qz,ram⟩,mt⟩
  exact ⟨log.map fun _ _ _ _ _ h => .inl (.inl h),by omega,selc,kc,dc,pdmaSpan log dma,
    prestrictedSpan log mem,
    g.transfer (by have t := mt.mem; rw [ram] at t; exact t),z,qz,mt⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {k : Nat} {b : PlatformState}

theorem pageIterP {q c : Nat} (he : EnvValid c6iMetalLayout e)
    (procE : u.regs[7] = entryAddr s) (hq : q ≤ 16110)
    (nz : 0#64 ≠ Direct.UserAlloc.pageUp u.regs[2])
    (head : PageHead u q c (view b)) (g : PageInv s u b.cpu.external)
    (sel : Selected w e s b) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b
      (PagePostP w e sig model s u (IterOut u q c) k b) := by
  have push : Frame (fun p => ¬ Window 0x123fe18 176 p) b.cpu.external
      (memStore b.cpu.external 0x123feb8 (0x20b87c : Addr)) :=
    (pushFrame _ _).mono fun _ h hw => h (by unfold Window at hw ⊢; omega)
  have le : (cursor4K q).toNat ≤ 0x103eeefff := (lastPage (by omega)).mpr hq
  have run : PRun s (7 + (5 + (1 + (16 + 4)))) (view b) (fun w' => ∃ z,
      PageCallAt u q c (view b).ram z ∧ MappedPost s 3 (q+1) 0x20b87c z w') := by
    refine PRun.cert s ((Registry.PC.PhysicalJournal.Checked.Vm.headCall head le).bind fun z hz => ?_)
    have call : MappedCall s 0x20b87c z := by
      refine ⟨hz.sp,?_,by decide,?_,?_⟩
      · rw [hz.ram]; exact word64_at _ _ _
      · rw [hz.di]; exact g.fix.words.proc.trans procE
      · rw [hz.ram]; exact (g.below push).fix.layout
    exact (Registry.PC.PhysicalJournal.Checked.Vm.pageMappedJ call hz.pc hz.va (by omega)).weaken fun w' p => ⟨z,hz,p⟩
  have seg := prunSel (k := k) (sig := sig) he sel run
    (fun z c qz mt ready => by
      obtain ⟨z0,hz,p⟩ := qz
      have fz : Frame BootPT.area b.cpu.external z0.ram := by rw [hz.ram]; exact pushTables _ _
      exact imageVia sel.image ((fz.trans (p.frame.mono fun _ h hw => by
        unfold BootPT.area at h; unfold Window at hw; omega)).trans (matchTables mt)) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed
    (S := fun _ => PagePostP w e sig model s u (IterOut u q c) k b)
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l1 c1} post => by
      obtain ⟨log1,len1,sel1,k1,d1,w1,⟨z,hz,p⟩,mt1⟩ := post
      have mem1 := prestrictedSpan log1 mem
      have dma1 := pdmaSpan log1 dma
      have gz : PageInv s u z.ram := by rw [hz.ram]; exact g.below push
      have gw : PageInv s u w1.ram := gz.below (p.frame.mono fun _ h hw => h (by unfold Window at hw ⊢; omega))
      have g1 : PageInv s u c1.cpu.external := gw.transfer mt1.mem
      have first : PagePostP w e sig model s u (fun z' => z' = view c1) k b l1 c1 :=
        ⟨log1.map fun _ _ _ _ _ h => .inl (.inl h),by omega,sel1,k1,d1,dma1,mem1,g1,view c1,rfl,Matches.refl _⟩
      have keep (r : Nat) (hr : r < 32) (no : r ∉ [0,1,2,4,6,7]) : (view c1).regs[r] = z.regs[r] := by
        rw [mt1.regs]; exact p.regs r hr no
      have pc1 : (view c1).pc = 0x20b87c := by rw [mt1.pc]; exact p.pc
      have sp1 : (view c1).regs[4] = 0x123fec0 := by rw [mt1.regs]; exact p.sp
      have bp1 := (keep 5 (by decide) (by decide)).trans hz.bp
      have bx1 := (keep 3 (by decide) (by decide)).trans hz.bx
      have run1 := (keep 13 (by decide) (by decide)).trans hz.run
      have size1 := (keep 15 (by decide) (by decide)).trans hz.size
      have lim1 := (keep 14 (by decide) (by decide)).trans hz.lim
      have low1 : (view c1).regs[12].setWidth 8 = 0#8 := by
        rw [keep 12 (by decide) (by decide)]; exact hz.low
      have ax1 : (view c1).regs[0] = if Kernel.Proofs.Direct.SlotModel.UserAlloc.emptyAt z.ram s 3 (q+1)
          then 0 else 1 := by
        rw [mt1.regs]; exact p.ax
      cases hE : Kernel.Proofs.Direct.SlotModel.UserAlloc.emptyAt z.ram s 3 (q+1)
      · rw [hE] at ax1
        have st := pvmStepP (model := model) (sig := sig) (k := l1) (u := u) he sel1 g1 dma1 mem1
          (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.nextUsedHead (q := q) pc1 (by simpa using ax1)
            sp1 bp1 bx1 size1 lim1 nz))
        exact ⟨_,st.weaken fun {l2 c2} p2 => first.trans (by
          obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,t2,mt2⟩ := p2
          exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,.inl ⟨0,.inr rfl,t2⟩,mt2⟩)⟩
      · rw [hE] at ax1
        by_cases eqs : bump ((c+1) * 4096) = Direct.UserAlloc.pageUp u.regs[2]
        · have st := pvmStepP (model := model) (sig := sig) (k := l1) (u := u) he sel1 g1 dma1 mem1
            (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.nextFreeFound pc1 (by simpa using ax1)
              sp1 bp1 bx1 run1 size1 low1 eqs))
          exact ⟨_,st.weaken fun {l2 c2} p2 => first.trans (by
            obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,t2,mt2⟩ := p2
            exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,.inr ⟨eqs,t2⟩,mt2⟩)⟩
        · have st := pvmStepP (model := model) (sig := sig) (k := l1) (u := u) he sel1 g1 dma1 mem1
            (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.nextFreeHead pc1 (by simpa using ax1)
              sp1 bp1 bx1 run1 size1 lim1 eqs))
          exact ⟨_,st.weaken fun {l2 c2} p2 => first.trans (by
            obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,t2,mt2⟩ := p2
            exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,.inl ⟨c+1,.inl rfl,t2⟩,mt2⟩)⟩)
  exact ⟨_,total⟩

theorem pageLeaveP {q c : Nat} (he : EnvValid c6iMetalLayout e) (hq : 16110 < q) (hq2 : q ≤ 16384)
    (head : PageHead u q c (view b)) (g : PageInv s u b.cpu.external)
    (sel : Selected w e s b) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external) :
    Resume.PlanCost e sig (PMmapTick w e sig model s) 9 k b (PagePostP w e sig model s u (PageOut u) k b) := by
  have gt : 0x103eeefff < (cursor4K q).toNat := by
    rcases Nat.lt_or_ge 0x103eeefff (cursor4K q).toNat with h | h
    · exact h
    · have := (lastPage (q := q) hq2).mp h
      omega
  have sv := g.saved
  refine pvmStepP (model := model) (sig := sig) (k := k) (u := u) he sel g dma mem
    (PRun.cert s ((Registry.PC.PhysicalJournal.Checked.Vm.headMiss head gt).weaken fun z h => ⟨.inr ?_,h.ram⟩))
  refine ⟨h.pc,h.sp,h.bp,?_,?_,?_⟩
  · rw [h.len]; exact sv.len
  · rw [h.addr]; exact sv.addr
  · rw [h.fixed,BitVec.setWidth_setWidth_of_le _ (by decide)]; exact sv.fixed

theorem pageLoopP (he : EnvValid c6iMetalLayout e) (procE : u.regs[7] = entryAddr s)
    (nz : 0#64 ≠ Direct.UserAlloc.pageUp u.regs[2]) :
    ∀ (r q c : Nat) {k : Nat} {b : PlatformState}, q + r = 16111 → c + 8192 ≤ q + 1 →
      PageHead u q c (view b) → PageInv s u b.cpu.external → Selected w e s b →
      FlowCert.DmaBacked b.cpu.external → restricted w b.cpu.external →
      ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b
        (PagePostP w e sig model s u (PageOut u) k b) := by
  intro r
  induction r with
  | zero =>
    intro q c k b eq hc head g sel dma mem
    exact ⟨_,pageLeaveP he (by omega) (by omega) head g sel dma mem⟩
  | succ r ih =>
    intro q c k b eq hc head g sel dma mem
    obtain ⟨m,first⟩ := pageIterP (model := model) (k := k) (sig := sig) he procE (by omega) nz head g sel dma mem
    obtain ⟨m2,total⟩ := RunGuardCold.Cost.bindIndexed
      (S := fun _ => PagePostP w e sig model s u (PageOut u) k b) first (fun {l c1} post => by
        have p1 := post
        obtain ⟨sp1,lo1,sel1,k1,d1,dma1,mem1,g1,z,out,mt⟩ := post
        rcases out with ⟨c',hc',hd⟩ | ⟨eqs,fd⟩
        · obtain ⟨m3,rest⟩ := ih (q+1) c' (k := l) (b := c1) (by omega) (by rcases hc' with h | h <;> omega)
            (hd.matches mt) g1 sel1 dma1 mem1
          exact ⟨m3,rest.weaken fun {l2 c2} p2 => p1.trans p2⟩
        · refine ⟨0,Resume.PlanCost.here ?_⟩
          exact ⟨sp1,lo1,sel1,k1,d1,dma1,mem1,g1,z,.inl ⟨q+1,c+1,by omega,by omega,by omega,eqs,fd⟩,mt⟩)
    exact ⟨_,total⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {k : Nat} {b : PlatformState} {m n : Ram} {S E p : Nat}

theorem pmapMapP {Q : View → Prop} {n : Nat} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (procE : u.regs[7] = entryAddr s) (hp : p+1 < 16384)
    (head : PMapHead S E p (view b)) (g : PageInv s u b.cpu.external)
    (sel : Selected w e s b) (dma : FlowCert.DmaBacked b.cpu.external)
    (mem : restricted w b.cpu.external)
    (back : ∀ {y : View}, y.pc = 0x20b8c3 → y.regs[0] = 0 → y.regs[4] = 0x123fec0 →
      y.regs[5] = 0x123ff10 → y.regs[13] = cursor4K (p+1) → y.regs[14] = cursor4K S →
      y.regs[3] = cursor4K E → y.regs[12].setWidth 8 = 0#8 →
      Registry.PC.PhysicalJournal.Cert n y (fun z => Q z ∧ z.ram = y.ram)) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b (PagePostP w e sig model s u Q k b) := by
  have push : Frame (fun p => ¬ Window 0x123fe18 176 p) b.cpu.external
      (memStore b.cpu.external 0x123feb8 (0x20b8c3 : Addr)) :=
    (pushFrame _ _).mono fun _ h hw => h (by unfold Window at hw ⊢; omega)
  have seg := prunSel (k := k) (sig := sig) he sel
    (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.pmapCall head))
    (fun z c q mt ready => imageVia sel.image ((pushTables _ (0x20b8c3 : Addr)).trans (by
      have t := matchTables mt
      rw [q.ram] at t
      exact t)) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PagePostP w e sig model s u Q k b)
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l c} post => by
      obtain ⟨log1,len1,selc,kc,dc,z,q,mt⟩ := post
      have memc := prestrictedSpan log1 mem
      have dmac := pdmaSpan log1 dma
      have fc : Frame Inputs (memStore b.cpu.external 0x123feb8 (0x20b8c3 : Addr)) c.cpu.external := by
        have t := mt.mem
        rw [q.ram] at t
        exact t
      have gc : PageInv s u c.cpu.external := (g.below push).transfer fc
      have caller : MapCaller s (cursor4K (p+1)) 0x123feb8 0x20b8c3 (view c) := by
        refine ⟨⟨⟨?_,?_,by decide,by decide,?_,by decide,gc.fix.layout,selc.image.slots s⟩,?_,?_,by decide,
          selc.memory.slots s⟩,SlotModel.UserAlloc.smallCursor hp,?_⟩
        · rw [mt.regs]; exact q.va
        · rw [mt.regs]; exact q.sp
        · exact (fc.load (stackInside (by decide) (by decide))).trans (word64_at _ _ _)
        · rw [mt.pc]; exact q.pc
        · rw [mt.regs,q.di]; exact g.fix.words.proc.trans procE
        · rw [cursor4K_nat (by omega)]; omega
      have map := selc.mapCheckedPhysS (model := model) (k := l) (sig := sig) he dmac caller memc
      obtain ⟨m2,total2⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PagePostP w e sig model s u Q k b)
        (map.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inr (.inr (.inl ⟨_,h⟩))) (fun {l2 d} post2 => by
          obtain ⟨span2,len2,memd,_,_,_,seld,dmad,kd,dd,live⟩ := post2
          have gd : PageInv s u d.cpu.external := gc.mapped hw hp live.frame live.layout
          have keep (r : Nat) (hr : r < 32) (no : r ∉ [0,1,2,4,6,7,8]) : (view d).regs[r] = z.regs[r] := by
            rw [live.regs r hr no,mt.regs]
          have cert := back live.pc live.result (by rw [live.sp]; decide)
            ((keep 5 (by decide) (by decide)).trans q.bp) ((keep 13 (by decide) (by decide)).trans q.page)
            ((keep 14 (by decide) (by decide)).trans q.start) ((keep 3 (by decide) (by decide)).trans q.stop)
            (by rw [keep 12 (by decide) (by decide)]; exact q.low)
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

theorem pmapLoopP (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (procE : u.regs[7] = entryAddr s) (hE : E < 16384) :
    ∀ (r p : Nat) {k : Nat} {b : PlatformState}, E = p + 1 + r →
      PMapHead S E p (view b) → PageInv s u b.cpu.external → Selected w e s b →
      FlowCert.DmaBacked b.cpu.external → restricted w b.cpu.external →
      ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b
        (PagePostP w e sig model s u (PageExit S) k b) := by
  intro r
  induction r with
  | zero =>
    intro p k b eq head g sel dma mem
    exact pmapMapP he hw procE (by omega) head g sel dma mem
      (fun pc ax h4 h5 h13 h14 h3 lw => (Registry.PC.PhysicalJournal.Checked.Vm.pmapLeave pc ax h4 h5 h13 h14 h3 lw
        (by omega) (by omega) (by omega)).weaken fun _ q => ⟨⟨q.1,q.2.1,q.2.2.1⟩,q.2.2.2⟩)
  | succ r ih =>
    intro p k b eq head g sel dma mem
    obtain ⟨m1,first⟩ := pmapMapP (model := model) (k := k) (sig := sig) (Q := PMapHead S E (p+1))
      he hw procE (by omega) head g sel dma mem
      (fun pc ax h4 h5 h13 h14 h3 lw => Registry.PC.PhysicalJournal.Checked.Vm.pmapNext pc ax h4 h5 h13 h14 h3 lw
        (by omega) (by omega))
    obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed
      (S := fun _ => PagePostP w e sig model s u (PageExit S) k b) first (fun {l c} post => by
        have p1 := post
        obtain ⟨_,_,selc,_,_,dmac,memc,gc,z,hz,mt⟩ := post
        obtain ⟨m2,rest⟩ := ih (p+1) (k := l) (b := c) (by omega) (hz.matches mt) gc selc dmac memc
        exact ⟨m2,rest.weaken fun {l2 d} p2 => p1.trans p2⟩)
    exact ⟨_,total⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x u : View}

theorem ppageEnd {v : Addr} {l l2 : Nat} {c d : PlatformState} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e) (r : Started s 19 x u)
    (span : Span e sig (PMmapTick w e sig model s) k b l c) (kc : Kept b c) (dc : DataKept b c)
    (pre : VmPostP w e sig model s u Q l c l2 d)
    (exit : ∀ z, Q z → z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = v)
    (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m l2 d (FreeDoneP w e sig model s u k b) := by
  obtain ⟨span2,_,sel,kd,dd,dma,_,g,z,qz,mt⟩ := pre
  obtain ⟨pc,sp,val⟩ := exit z qz
  obtain ⟨m,fin⟩ := pmmapFinishV (model := model) (sig := sig) (l4 := l2) he r (by rw [mt.pc]; exact pc)
    (by rw [mt.regs]; exact sp) (by rw [mt.regs]; exact val) g sel dma nb
  refine ⟨m,fin.weaken ?_⟩
  rintro l5 c5 ⟨span5,sel5,k5,d5,dma5,z5,posted,mt5⟩
  exact ⟨span.trans (span2.trans span5),sel5,kc.trans (kd.trans k5),dc.trans (dd.trans d5),dma5,z5,v,
    posted,mt5⟩
end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x : View}

theorem ppageMiss {u z : View} {l : Nat} {c : PlatformState}
    (he : EnvValid c6iMetalLayout e) (hw : valid w) (r : Started s 19 x u)
    (span : Span e sig (PMmapTick w e sig model s) k b l c) (kc : Kept b c) (dc : DataKept b c)
    (sel : Selected w e s c) (dma : FlowCert.DmaBacked c.cpu.external) (mem : restricted w c.cpu.external)
    (g : FixInv s u c.cpu.external) (mt : Matches z (view c))
    (out : z.pc = 0x20b8f0 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[5] = 0x123ff10 ∧ z.regs[13] = u.regs[2] ∧
      z.regs[14] = u.regs[6] ∧ z.regs[12].setWidth 32 = fixedOf u.regs[8])
    (nf : fixedOf u.regs[8] = 0) (nz : u.regs[2] ≠ 0) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m l c (FreeDoneP w e sig model s u k b) := by
  obtain ⟨pc,sp,bp,lenR,addrR,fixedR⟩ := out
  have hp : MmapHugeAt (rebase u c.cpu.external) (view c) :=
    missEntry (u := u) (z := view c) g (by rw [mt.pc]; exact pc) (by rw [mt.regs]; exact sp) (by rw [mt.regs]; exact bp)
      (by rw [mt.regs]; exact lenR) (by rw [mt.regs]; exact addrR) (by rw [mt.regs]; exact fixedR)
  have run1 := phugeBackJB hp r.proc g.layout
  by_cases short : (bump (hugeBytes s)).toNat < u.regs[2].toNat
  · have run := run1.bind (m := 7) (Q := fun z' => ExitAt 0xfffffffffffffff4 z' ∧
        FixInv s u z'.ram ∧ UserState.Image z'.ram) fun y hb => by
      refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.hugeShortKept hb.toHugeBack nf short)).weaken ?_
      intro z' q
      refine ⟨⟨q.1,q.2.1,q.2.2.1⟩,?_,?_⟩
      · rw [q.2.2.2]; exact fixRebase g hb
      · rw [q.2.2.2]; exact sel.image.frame (protectedScratch hb.frame)
    have seg := prunKept (k := l) (sig := sig) he sel (Matches.refl _) run
      (fun z' c' q mt' ready => imageVia q.2.2 (matchTables mt') ready)
    obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
      (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l1 c1} post => by
        obtain ⟨log1,len1,sel1,k1,d1,z1,⟨ex,gz,_⟩,mt1⟩ := post
        exact ppageEnd (v := 0xfffffffffffffff4) (Q := (ExitAt 0xfffffffffffffff4)) he r span kc dc
          ⟨log1.map fun _ _ _ _ _ h => .inl (.inl h),by omega,sel1,k1,d1,pdmaSpan log1 dma,
            prestrictedSpan log1 mem,gz.transfer mt1.mem,z1,ex,mt1⟩
          (fun _ x => x) enomem_ne)
    exact ⟨_,total⟩
  · obtain ⟨nzU,one,room⟩ := freeFacts0 (s := s) (n := u.regs[2]) short nz
    have run := run1.bind (m := 14) (Q := fun z' => SearchHead u (bump (hugeBytes s)) 0 0 z' ∧
        FixInv s u z'.ram ∧ UserState.Image z'.ram) fun y hb => by
      refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.searchEntry hb nf short room)).weaken ?_
      intro z' q
      refine ⟨q.1.unrebase,?_,?_⟩
      · rw [q.2]; exact fixRebase g hb
      · rw [q.2]; exact sel.image.frame (protectedScratch hb.frame)
    have seg := prunKept (k := l) (sig := sig) he sel (Matches.refl _) run
      (fun z' c' q mt' ready => imageVia q.2.2 (matchTables mt') ready)
    obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
      (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l1 c1} post => by
        obtain ⟨log1,len1,sel1,k1,d1,z1,⟨sh,gz,_⟩,mt1⟩ := post
        have mem1 := prestrictedSpan log1 mem
        have dma1 := pdmaSpan log1 dma
        have g1 : FixInv s u c1.cpu.external := gz.transfer mt1.mem
        have first : VmPostP w e sig model s u (fun z' => z' = view c1) l c l1 c1 :=
          ⟨log1.map fun _ _ _ _ _ h => .inl (.inl h),by omega,sel1,k1,d1,dma1,mem1,g1,view c1,rfl,Matches.refl _⟩
        obtain ⟨m2,loop⟩ := searchLoopP (model := model) (sig := sig) he r.proc nzU (hugePages s - 1) 0 0
          (k := l1) (b := c1) (by omega) (Nat.le_refl 0) (sh.matches mt1) g1 sel1 dma1 mem1
        obtain ⟨m3,total3⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
          (loop.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => h) (fun {l2 c2} post2 => by
            have p2 := first.trans post2
            obtain ⟨sp2,lo2,sel2,k2,dd2,dma2,mem2,g2,z2,out,mt2⟩ := post2
            rcases out with ⟨q,cc,pos,le,hq,eqs,f⟩ | miss
            · have hq16 : q < 16384 := by have := hugePages_bound s; omega
              have f2 : SearchFound u q (view c2) :=
                ⟨by rw [mt2.pc]; exact f.pc,by rw [mt2.regs]; exact f.sp,by rw [mt2.regs]; exact f.bp,
                  by rw [mt2.regs]; exact f.bx,by rw [mt2.regs]; exact f.size⟩
              have st := vmStepP (model := model) (sig := sig) (k := l2) (u := u) he sel2 g2 dma2 mem2
                (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.foundEntry f2 eqs pos le hq16))
              obtain ⟨m4,total4⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
                (st.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => h) (fun {l3 c3} post3 => by
                  have p3 := p2.trans post3
                  obtain ⟨_,_,sel3,_,_,dma3,mem3,g3,z3,fh,mt3⟩ := post3
                  obtain ⟨m5,loop2⟩ := freeLoopP (model := model) (sig := sig) (a := q+1-cc) he hw r.proc
                    (E := q+1) (by omega) (cc-1) (q+1-cc) (k := l3) (b := c3) (by omega) (fh.matches mt3)
                    g3 sel3 dma3 mem3
                  obtain ⟨m6,total6⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
                    (loop2.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => h) (fun {l4 c4} post4 => by
                      have nb : cursor2M (q+1-cc) ≠ KernelObjects.Dispatch.kBlock := by
                        rw [Ne,addr_eq]
                        change ¬ (cursor2M (q+1-cc)).toNat = 0x4000000000000000
                        rw [cursor2M_nat (by omega)]
                        omega
                      exact ppageEnd (v := cursor2M (q+1-cc)) he r span kc dc (p3.trans post4)
                        (fun _ x => x) nb)
                  exact ⟨_,total6⟩)
              exact ⟨_,total4⟩
            · exact ppageEnd (v := 0xfffffffffffffff4) (Q := (ExitAt 0xfffffffffffffff4)) he r span kc dc
                (first.trans (⟨sp2,lo2,sel2,k2,dd2,dma2,mem2,g2,z2,miss,mt2⟩ :
                  VmPostP w e sig model s u (ExitAt 0xfffffffffffffff4) l1 c1 l2 c2)) (fun _ x => x) enomem_ne)
        exact ⟨_,total3⟩)
    exact ⟨_,total⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x : View}

theorem ppageFoundPath {u : View} {q c l : Nat} {d : PlatformState}
    (he : EnvValid c6iMetalLayout e) (hw : valid w) (r : Started s 19 x u)
    (pre : PagePostP w e sig model s u (PageFound u q) k b l d)
    (eq : bump (c * 4096) = Direct.UserAlloc.pageUp u.regs[2]) (pos : 0 < c) (le : c ≤ q) (hq : q < 16383) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m l d (FreeDoneP w e sig model s u k b) := by
  have p0 := pre
  obtain ⟨_,_,sel,_,_,dma,mem,g,z,qz,mt⟩ := pre
  have st := pvmStepP (model := model) (sig := sig) (k := l) (u := u) he sel g dma mem
    (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.pageFoundEntry (qz.matches mt) eq pos le hq))
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
    st (fun {l3 c3} post3 => by
      have p3 := p0.trans post3
      obtain ⟨_,_,sel3,_,_,dma3,mem3,g3,z3,fh,mt3⟩ := post3
      obtain ⟨m2,loop⟩ := pmapLoopP (model := model) (sig := sig) (S := q+1-c) (E := q) he hw r.proc
        (by omega) (c-1) (q-c) (k := l3) (b := c3) (by omega) (fh.matches mt3) g3 sel3 dma3 mem3
      obtain ⟨m3,total3⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
        loop (fun {l4 c4} post4 => by
          have p4 := p3.trans post4
          obtain ⟨span4,_,sel4,k4,d4,dma4,mem4,g4,z4,ex4,mt4⟩ := p4
          have nb : cursor4K (q+1-c) ≠ KernelObjects.Dispatch.kBlock := by
            rw [Ne,addr_eq]
            change ¬ (cursor4K (q+1-c)).toNat = 0x4000000000000000
            rw [cursor4K_nat (by omega)]
            omega
          exact ppageEnd (v := cursor4K (q+1-c)) (Q := PageExit (q+1-c)) he r span4 k4 d4
            ⟨.zero _ _,Nat.le_refl _,sel4,.refl _,.refl _,dma4,mem4,g4.fix,z4,ex4,mt4⟩ (fun _ x => x) nb)
      exact ⟨_,total3⟩)
  exact ⟨_,total⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x u : View}

theorem ppageBegin {ec : Nat} (he : EnvValid c6iMetalLayout e) (sel : Selected w e s b)
    (r : Started s 19 x u) (mt0 : Matches u (view b)) (imgX : UserState.Image x.ram)
    (ar : Arena s x.ram) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external)
    (len : x.regs[6] ≠ 0) (anon : x.regs[10].setWidth 32 &&& 0x20#32 ≠ 0)
    (small : x.regs[6].toNat ≤ 0x1fffff)
    (entry : ∀ {y : View}, MmapPro u y → Registry.PC.PhysicalJournal.Cert ec y (MmapPageAt u)) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b
      (PagePostP w e sig model s u (StartOut u) k b) := by
  have near (y : View) : Frame (fun p => ¬ Window 0x123fe18 200 p) y.ram
      (memStore (memStore (memStore (memStore y.ram 0x123fedc (y.regs[12].setWidth 32)) 0x123fed0 y.regs[14])
        0x123fec8 y.regs[13]) 0x123feb8 (0x20b83c : Addr)) :=
    (setupFrame _ _ _ _ _).mono fun _ h hw => h (by unfold Window at hw ⊢; omega)
  have more := r.extra rfl
  have pc : u.pc = 0x201190 := r.pc
  have start : PRun s (26 + (ec + (9 + (5 + (1 + (16 + 4)))))) u (fun w' => ∃ y1 z,
      MmapPageAt u y1 ∧ PageFirstCall u y1 z ∧ MappedPost s 3 8192 0x20b83c z w') := by
    refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.mmapPro pc r.sp r.ret
      (by rw [r.second]; exact len) (by rw [more.1]; exact anon))).bind fun y hp => ?_
    refine (PRun.cert s (entry hp)).bind fun y1 h1 => ?_
    refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.pageSetup h1)).bind fun z c => ?_
    have call : MappedCall s 0x20b83c z := by
      refine ⟨c.sp,?_,by decide,?_,?_⟩
      · rw [c.ram]; exact word64_at _ _ _
      · rw [c.di]; exact h1.proc.trans r.proc
      · rw [c.ram]; exact ((pageFix r (by exact ar) h1).low (near y1)).layout
    exact (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.pageMappedJ call c.pc (c.va.trans firstPage)
      (by decide))).weaken fun w' p => ⟨y1,z,h1,c,p⟩
  have imgU := imgX.frame r.protected
  have seg := prunKept (k := k) (sig := sig) he sel mt0 start
    (fun z' c' q mt ready => by
      obtain ⟨y1,z,h1,c,p⟩ := q
      refine imageVia ?_ (matchTables mt) ready
      have iz : UserState.Image z.ram := by
        rw [c.ram]
        exact (imgU.frame (protectedScratch h1.frame)).frame
          (protectedScratch ((setupFrame _ _ _ _ _).mono fun _ h hw => h (by unfold Window at hw ⊢; omega)))
      exact iz.frame (protectedScratch (p.frame.mono fun _ h hw => h (by unfold Window at hw ⊢; omega))))
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PagePostP w e sig model s u (StartOut u) k b)
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l1 c1} post => by
      obtain ⟨log1,len1,sel1,k1,d1,w1,⟨y1,z,h1,c,p⟩,mt1⟩ := post
      have mem1 := prestrictedSpan log1 mem
      have dma1 := pdmaSpan log1 dma
      have fixZ : FixInv s u z.ram := by rw [c.ram]; exact (pageFix r (by exact ar) h1).low (near y1)
      have gw : PageInv s u w1.ram :=
        ⟨fixZ.low (p.frame.mono fun _ h hw => h (by unfold Window at hw ⊢; omega)),
          (savedSetup h1 c).frame p.frame fun q h hw => by unfold Window at h hw; omega⟩
      have g1 : PageInv s u c1.cpu.external := gw.transfer mt1.mem
      have first : PagePostP w e sig model s u (fun z' => z' = view c1) k b l1 c1 :=
        ⟨log1.map fun _ _ _ _ _ h => .inl (.inl h),by omega,sel1,k1,d1,dma1,mem1,g1,view c1,rfl,
          Matches.refl _⟩
      have keep (q : Nat) (hq : q < 32) (no : q ∉ [0,1,2,4,6,7]) : (view c1).regs[q] = z.regs[q] := by
        rw [mt1.regs]; exact p.regs q hq no
      have pc1 : (view c1).pc = 0x20b83c := by rw [mt1.pc]; exact p.pc
      have sp1 : (view c1).regs[4] = 0x123fec0 := by rw [mt1.regs]; exact p.sp
      have bp1 := (keep 5 (by decide) (by decide)).trans c.bp
      have bx1 := (keep 3 (by decide) (by decide)).trans c.bx
      have size1 := (keep 15 (by decide) (by decide)).trans c.size
      have ax1 : (view c1).regs[0] = if Kernel.Proofs.Direct.SlotModel.UserAlloc.emptyAt z.ram s 3 8192
          then 0 else 1 := by
        rw [mt1.regs]; exact p.ax
      have nz : 0#64 ≠ Direct.UserAlloc.pageUp u.regs[2] :=
        pageNz (by rw [r.second]; exact len) (by rw [r.second]; exact small)
      cases hE : Kernel.Proofs.Direct.SlotModel.UserAlloc.emptyAt z.ram s 3 8192
      · rw [hE] at ax1
        have st := pvmStepP (model := model) (sig := sig) (k := l1) (u := u) he sel1 g1 dma1 mem1
          (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.firstUsedNext pc1 (by simpa using ax1)
            sp1 bp1 bx1 size1 nz))
        exact ⟨_,st.weaken fun {l2 c2} p2 => first.trans (by
          obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,t2,mt2⟩ := p2
          exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,.inl ⟨0,by omega,t2⟩,mt2⟩)⟩
      · rw [hE] at ax1
        by_cases eq1 : (0x1000#64 : Addr) = Direct.UserAlloc.pageUp u.regs[2]
        · have st := pvmStepP (model := model) (sig := sig) (k := l1) (u := u) he sel1 g1 dma1 mem1
            (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.firstFound pc1 (by simpa using ax1)
              sp1 bp1 bx1 size1 eq1))
          exact ⟨_,st.weaken fun {l2 c2} p2 => first.trans (by
            obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,t2,mt2⟩ := p2
            exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,.inr ⟨eq1,t2⟩,mt2⟩)⟩
        · have st := pvmStepP (model := model) (sig := sig) (k := l1) (u := u) he sel1 g1 dma1 mem1
            (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.firstFreeNext pc1 (by simpa using ax1)
              sp1 bp1 bx1 size1 eq1))
          exact ⟨_,st.weaken fun {l2 c2} p2 => first.trans (by
            obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,t2,mt2⟩ := p2
            exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,.inl ⟨1,Nat.le_refl 1,t2⟩,mt2⟩)⟩)
  exact ⟨_,total⟩

theorem ppageBody {ec : Nat} (he : EnvValid c6iMetalLayout e) (hw : valid w) (sel : Selected w e s b)
    (r : Started s 19 x u) (mt0 : Matches u (view b)) (imgX : UserState.Image x.ram)
    (ar : Arena s x.ram) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external)
    (hf : PageFree x)
    (entry : ∀ {y : View}, MmapPro u y → Registry.PC.PhysicalJournal.Cert ec y (MmapPageAt u)) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b (FreeDoneP w e sig model s u k b) := by
  obtain ⟨m,begin⟩ := ppageBegin (model := model) (k := k) (sig := sig) he sel r mt0 imgX ar dma mem
    hf.len hf.anon hf.small entry
  obtain ⟨m1,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
    begin (fun {l1 c1} pp => by
      have nfU : fixedOf u.regs[8] = 0 := by rw [(r.extra rfl).1]; exact hf.nf
      have nzU : u.regs[2] ≠ 0 := by rw [r.second]; exact hf.len
      have nz : 0#64 ≠ Direct.UserAlloc.pageUp u.regs[2] :=
        pageNz nzU (by rw [r.second]; exact hf.small)
      have p1 := pp
      obtain ⟨span1,len1,sel1,k1,d1,dma1,mem1,g1,z,out,mt⟩ := pp
      rcases out with ⟨cc,hc,hd⟩ | ⟨eq1,fd⟩
      · obtain ⟨m2,loop⟩ := pageLoopP (model := model) (sig := sig) he r.proc nz (16111 - 8192) 8192 cc
          (k := l1) (b := c1) (by omega) (by omega) (hd.matches mt) g1 sel1 dma1 mem1
        obtain ⟨m3,total3⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
          loop (fun {l2 c2} post2 => by
            have p2 := p1.trans post2
            obtain ⟨span2,len2,sel2,k2,d2,dma2,mem2,g2,z2,out2,mt2⟩ := post2
            rcases out2 with ⟨q,c,pos,le,hq,eqs,f⟩ | miss
            · exact ppageFoundPath he hw r (p1.trans (⟨span2,len2,sel2,k2,d2,dma2,mem2,g2,z2,f,mt2⟩ :
                PagePostP w e sig model s u (PageFound u q) l1 c1 l2 c2)) eqs pos (by omega) hq
            · obtain ⟨span,_,_,kc,dc,_,_,_,_⟩ := p2
              exact ppageMiss he hw r span kc dc sel2 dma2 mem2 g2.fix mt2 miss nfU nzU)
        exact ⟨_,total3⟩
      · have one : bump (1 * 4096) = Direct.UserAlloc.pageUp u.regs[2] := by
          rw [← eq1]; decide
        exact ppageFoundPath he hw r (⟨span1,len1,sel1,k1,d1,dma1,mem1,g1,z,fd,mt⟩ :
          PagePostP w e sig model s u (PageFound u 8192) k b l1 c1) one (by omega) (by omega) (by omega))
  exact ⟨_,total⟩
end

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
