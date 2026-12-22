import Kernel.Proofs.FamilyVmPhysMmapSmallRow
import Kernel.Proofs.FamilyVmMmapHugeAlloc

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotMap
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (HugeCaller HugeReturned cursor2M cursor2M_nat kept brkArea BrkBounds)
open Kernel.Proofs.Direct.UserMap (LayoutWords layoutArea count_nat current)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.SlotModel.UserImage (offHuge hugeEntry hugeSlice MappedCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
open Kernel.Spec.PageTable (hugeBytes)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

section
variable {s : Fin 16} {u y : View}

theorem phugeBackJB (h : MmapHugeAt u y)
    (procE : u.regs[7] = entryAddr s) (lay : LayoutWords u.ram) :
    PRun s (3 + 17) y (HugeBackWithFramePointer u (bump (hugeBytes s))) := by
  refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.hugeCall h)).bind fun z c => ?_
  obtain ⟨pc,sp,bx,di,bpz,r12,r13,r14,ram⟩ := c
  have push := pushFrame y.ram (0x20b903 : Addr)
  rw [← ram] at push
  have layZ : LayoutWords z.ram := by
    refine lay.frame ((h.frame.mono fun p hp => ?_).trans (push.mono fun p hp => ?_)) <;>
      (unfold layoutArea Window at hp; unfold Window; omega)
  have hc : HugeCaller s 0x123feb0 0x20b903 z := by
    refine ⟨⟨by rw [sp]; decide,⟨by decide,by decide,fun q lo hi => ?_⟩,by decide,?_⟩,pc,di.trans procE,
      by decide,layZ.size s⟩
    · simp only [BitVec.reduceToNat] at lo hi
      exact .inr (.inl ⟨by omega,by omega⟩)
    · rw [ram]
      exact word64_at _ _ _
  refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.user_huge_bytes hc (by decide))).weaken
    fun w hr => ?_
  have keep (k : Nat) (hk : k < 32) (no : k ∉ [0,1,4,7]) : w.regs[k] = z.regs[k] := hr.regs k hk no
  have back : Frame (fun p => ¬ Window 0x123feb0 16 p) y.ram w.ram :=
    (push.mono fun p hp hw => hp (by unfold Window at hw ⊢; omega)).trans
      (hr.frame.mono fun p hp hw => hp (by simp only [BitVec.reduceToNat] at hw ⊢; unfold Window at hw ⊢; omega))
  have word (a : Addr) (lo : 0x123fec0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) :
      memLoad w.ram a 64 = memLoad y.ram a 64 :=
    back.load ⟨by omega,by omega,fun q l2 h2 => by unfold Window; omega⟩
  refine ⟨⟨hr.pc,by rw [hr.sp]; decide,hr.bytes,(keep 3 (by decide) (by decide)).trans bx,
    (keep 14 (by decide) (by decide)).trans (r14.trans h.addr),
    (keep 13 (by decide) (by decide)).trans (r13.trans h.len),?_,
    h.frame.trans (back.mono fun p hp hw => hp (by unfold Window at hw ⊢; omega)),
    (word _ (by decide) (by decide)).trans h.bx,(word _ (by decide) (by decide)).trans h.r12,
    (word _ (by decide) (by decide)).trans h.r13,(word _ (by decide) (by decide)).trans h.r14,
    (word _ (by decide) (by decide)).trans h.r15,(word _ (by decide) (by decide)).trans h.bp,
    (word _ (by decide) (by decide)).trans h.ret⟩,(keep 5 (by decide) (by decide)).trans bpz,
    (word _ (by decide) (by decide)).trans h.proc⟩
  rw [keep 12 (by decide) (by decide),r12]
  exact h.fixed

end

section
variable {s : Fin 16} {u y z : View} {i stop : Nat} {hb : Addr}

theorem phugeRangeJ (h : HugeBackWithFramePointer u hb y) (c : Registry.PC.Journal.HugeFixedCall u y.ram z)
    (a : Arena s u.ram) (procE : u.regs[7] = entryAddr s) (le : i ≤ stop)
    (hp : stop ≤ UserImage.hugePages s) (h16 : stop ≤ 16384)
    (va : u.regs[6] = cursor2M i) (finish : Direct.UserAlloc.hugeUp u.regs[2] + u.regs[6] = cursor2M stop) :
    PRRun s (plain2M s i stop u.ram + if current u.ram s then 2 else 0) z
      (RangeDone s 0x123fea8 0x20b95a z) := by
  have fz : Frame (fun p => ¬ Window 0x123fe18 256 p) u.ram z.ram := by
    refine h.frame.trans ?_
    rw [c.ram]
    exact pushScratch _ _
  have az : Arena s z.ram := a.scratch fz
  have arg : RangeCall s 0x123fea8 0x20b95a z := by
    refine ⟨c.di.trans (h.procw.trans procE),az.layout,⟨by decide,by decide⟩,by rw [c.sp]; decide,?_,
      by decide,az.root⟩
    rw [c.ram]
    exact word64_at _ _ _
  have run := prangeJ arg (Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.user_unmap_huge_range arg le hp c.pc
    (c.va.trans va) (by rw [c.size,c.va]; exact finish))
  rw [cost2M_eq arg.room le h16 fz,scratch_current fz] at run
  exact run

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {i j stop k : Nat} {b : PlatformState}

def PHugeNext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) (u : View) (Q : View → Prop) (k : Nat) (b : PlatformState) : Resume.Post := fun l c =>
  Span e sig (PMmapTick w e sig model s) k b l c ∧ k ≤ l ∧ Selected w e s c ∧ Kept b c ∧
    DataKept b c ∧ FlowCert.DmaBacked c.cpu.external ∧ restricted w c.cpu.external ∧
    FixInv s u c.cpu.external ∧ ∃ z, Q z ∧ Matches z (view c)

theorem phugeMap {Q : View → Prop} {n : Nat} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (procE : u.regs[7] = entryAddr s) (base : u.regs[6] = cursor2M i) (hj : j < hugePages s)
    (head : HugeTop u i j stop (view b)) (g : FixInv s u b.cpu.external)
    (sel : Selected w e s b) (dma : FlowCert.DmaBacked b.cpu.external)
    (mem : restricted w b.cpu.external)
    (back : ∀ {y : View}, y.pc = 0x20b97d → y.regs[0] = 0 → y.regs[4] = 0x123fec0 →
      y.regs[5] = 0x123ff10 → y.regs[12] = cursor2M j - cursor2M i → y.regs[13] = cursor2M stop →
      y.regs[14] = u.regs[6] → Registry.PC.PhysicalJournal.Cert n y (fun z => Q z ∧ z.ram = y.ram)) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b (PHugeNext w e sig model s u Q k b) := by
  have seg := prunSel (k := k) (sig := sig) he sel
    (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.hugeCallJ head.toHugeHead head.sp head.bp base))
    (fun z c q mt ready => imageVia sel.image ((pushTables _ (0x20b97d : Addr)).trans (by
      have t := matchTables mt
      rw [q.ram] at t
      exact t)) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PHugeNext w e sig model s u Q k b)
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l c} post => by
      obtain ⟨log1,len1,selc,kc,dc,z,q,mt⟩ := post
      have memc := prestrictedSpan log1 mem
      have dmac := pdmaSpan log1 dma
      have fc : Frame Inputs (memStore b.cpu.external 0x123feb8 (0x20b97d : Addr)) c.cpu.external := by
        have t := mt.mem
        rw [q.ram] at t
        exact t
      have gc : FixInv s u c.cpu.external :=
        (g.low ((pushFrame _ _).mono fun _ h hw => h (by unfold Window at hw ⊢; omega))).transfer fc
      have call : MappedCall s 0x20b97d (view c) := by
        refine ⟨?_,?_,by decide,?_,gc.layout⟩
        · rw [mt.regs]; exact q.sp
        · exact (fc.load (stackInside (by decide) (by decide))).trans (word64_at _ _ _)
        · rw [mt.regs,q.di]; exact g.words.proc.trans procE
      have ip : c.cpu.RIP = 0x207930 := by
        show (view c).pc = _
        rw [mt.pc]; exact q.pc
      have va : c.cpu.GPR[6] = cursor2M j := by
        show (view c).regs[6] = _
        rw [mt.regs]; exact q.va
      have map := selc.mapHugeCheckedPhysS (model := model) (k := l) (sig := sig) he dmac call ip va hj memc
      obtain ⟨m2,total2⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PHugeNext w e sig model s u Q k b)
        (map.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inr (.inr (.inr ⟨_,_,h⟩))) (fun {l2 d} post2 => by
          obtain ⟨span2,len2,memd,_,_,_,seld,dmad,kd,dd,live⟩ := post2
          have gd : FixInv s u d.cpu.external := gc.mappedHuge hw hj live.frame live.layout
          have keep (r : Nat) (hr : r < 32) (no : r ∉ [0,1,2,4,6,7,8]) : (view d).regs[r] = z.regs[r] := by
            rw [live.regs r hr no,mt.regs]
          have cert := back live.pc live.ax live.sp
            ((keep 5 (by decide) (by decide)).trans q.bp) ((keep 12 (by decide) (by decide)).trans q.r12)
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
              ((span2.map fun _ _ _ _ _ h => .inr (.inr (.inr ⟨_,_,h⟩))).trans (log3.map fun _ _ _ _ _ h => .inl (.inl h)))),
            by omega,sel3,kc.trans (kd.trans k3),dc.trans (dd.trans d3),pdmaSpan log3 dmad,
            prestrictedSpan log3 memd,gd.transfer f3,z3,q3.1,mt3⟩)
      exact ⟨_,total2⟩)
  exact ⟨_,total⟩

theorem phugeLoop (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (procE : u.regs[7] = entryAddr s) (base : u.regs[6] = cursor2M i) (hs : stop ≤ hugePages s) :
    ∀ (r j : Nat) {k : Nat} {b : PlatformState}, stop = j + 1 + r →
      HugeTop u i j stop (view b) → FixInv s u b.cpu.external → Selected w e s b →
      FlowCert.DmaBacked b.cpu.external → restricted w b.cpu.external →
      ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b
        (PHugeNext w e sig model s u (SmallExit u) k b) := by
  have hb := hugePages_bound s
  intro r
  induction r with
  | zero =>
    intro j k b eq head g sel dma mem
    exact phugeMap he hw procE base (by omega) head g sel dma mem
      (fun pc ax h4 _ h12 h13 h14 => Registry.PC.PhysicalJournal.Checked.Vm.hugeLeave pc ax h4 h12 h13 h14 base
        (by omega) (by omega) (by omega))
  | succ r ih =>
    intro j k b eq head g sel dma mem
    obtain ⟨m1,first⟩ := phugeMap (model := model) (k := k) (sig := sig) (Q := HugeTop u i (j+1) stop)
      he hw procE base (by omega) head g sel dma mem
      (fun pc ax h4 h5 h12 h13 h14 => (Registry.PC.PhysicalJournal.Checked.Vm.hugeNext pc ax h12 h13 h14 base
        (by omega) (by omega)).weaken fun _ q => ⟨⟨q.1,q.2.2.1.trans h4,q.2.2.2.trans h5⟩,q.2.1⟩)
    obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed
      (S := fun _ => PHugeNext w e sig model s u (SmallExit u) k b) first (fun {l c} post => by
        obtain ⟨span1,len1,selc,kc,dc,dmac,memc,gc,z,hz,mt⟩ := post
        obtain ⟨m2,rest⟩ := ih (j+1) (k := l) (b := c) (by omega) (hz.matches mt) gc selc dmac memc
        refine ⟨m2,rest.weaken ?_⟩
        rintro l2 d ⟨span2,len2,seld,kd,dd,dmad,memd,gd,z2,q2,mt2⟩
        exact ⟨span1.trans span2,by omega,seld,kc.trans kd,dc.trans dd,dmad,memd,gd,z2,q2,mt2⟩)
    exact ⟨_,total⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x u : View}

theorem phugeBody {i stop ec : Nat} (he : EnvValid c6iMetalLayout e) (hw : valid w) (sel : Selected w e s b)
    (r : Started s 19 x u) (mt0 : Matches u (view b)) (imgX : UserState.Image x.ram)
    (ar : Arena s x.ram) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external)
    (hf : HugeFits s x i stop)
    (entry : ∀ {y : View}, MmapPro u y → Registry.PC.PhysicalJournal.Cert ec y (MmapHugeAt u)) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b (fun l d =>
      Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
        FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d)) := by
  have more := r.extra rfl
  have pc : u.pc = 0x201190 := r.pc
  have hb16 := hugePages_bound s
  have hs16 : stop ≤ 16384 := Nat.le_trans hf.hs hb16
  have start : PRun s (26 + (ec + ((3 + 17) + 18))) u (fun z => ∃ y,
      HugeBackWithFramePointer u (bump (hugeBytes s)) y ∧ Registry.PC.Journal.HugeFixedCall u y.ram z) := by
    refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.mmapPro pc r.sp r.ret
      (by rw [r.second]; exact hf.len) (by rw [more.1]; exact hf.anon))).bind fun y hp => ?_
    refine (PRun.cert s (entry hp)).bind fun y1 h1 => ?_
    refine (phugeBackJB h1 r.proc (r.arena ar).layout).bind fun y2 h2 => ?_
    exact (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.hugeFixedCall h2 (by rw [more.1]; exact hf.fixed)
      (by rw [r.first]; exact hf.al) (by rw [r.first]; exact hf.gt)
      (by rw [r.first,r.second]; exact hf.fits))).weaken fun z c => ⟨y2,h2,c⟩
  have imgU := imgX.frame r.protected
  have imgZ : ∀ {y z : View}, HugeBackWithFramePointer u (bump (hugeBytes s)) y → Registry.PC.Journal.HugeFixedCall u y.ram z →
      UserState.Image z.ram := fun hp c => by
    rw [c.ram]
    exact (imgU.frame (protectedScratch hp.frame)).frame (protectedScratch (pushScratch _ _))
  have seg := prunKept (k := k) (sig := sig) he sel mt0 start
    (fun z c q mt ready => by
      obtain ⟨y,hp,cz⟩ := q
      exact imageVia (imgZ hp cz) (matchTables mt) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
      Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
        FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d))
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l1 c1} post => by
      obtain ⟨log1,_,sel1,k1,d1,z,⟨y,hp,cz⟩,mt1⟩ := post
      have mem1 := prestrictedSpan log1 mem
      have dma1 := pdmaSpan log1 dma
      have va : u.regs[6] = cursor2M i := r.first.trans hf.va
      have fin : Direct.UserAlloc.hugeUp u.regs[2] + u.regs[6] = cursor2M stop := by
        rw [r.second,r.first]; exact hf.finish
      have range := phugeRangeJ hp cz (r.arena ar) r.proc (Nat.le_of_lt hf.lt) hf.hs hs16 va fin
      have seg2 := prrunKept (k := l1) (sig := sig) he sel1 mt1 range
        (fun z' c' q' mt' ready => imageVia (q'.mem.image (imgZ hp cz)) (matchTables mt') ready)
      obtain ⟨m2,total2⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
          Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
            FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d))
        (seg2.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl h) (fun {l2 c2} post2 => by
          obtain ⟨log2,_,sel2,k2,d2,wv,rd,mt2⟩ := post2
          have mem2 : restricted w c2.cpu.external :=
            restrictedSpan (model := c1) (log2.map fun _ _ _ _ _ h => (PLogR.vm (model := c1) h).step.2) mem1
          have dma2 : FlowCert.DmaBacked c2.cpu.external :=
            dmaSpan (model := c1) (log2.map fun _ _ _ _ _ h => PLogR.vm (model := c1) h) dma1
          have g2 : FixInv s u c2.cpu.external := (hugeStart r (by exact ar) hp cz rd).transfer mt2.mem
          have kp (q : Nat) (hq : q < 32) (no : q ∉ [0,1,2,4,6,7,8,9,10,11]) : wv.regs[q] = z.regs[q] :=
            rd.regs q hq no
          have entry := Registry.PC.PhysicalJournal.Checked.Vm.hugeLoopEntry (u := u) rd.pc
            ((kp 13 (by decide) (by decide)).trans cz.r13) ((kp 14 (by decide) (by decide)).trans cz.r14)
            va fin hf.lt hs16
          have seg3 := prunKept (k := l2) (sig := sig) he sel2 mt2 (PRun.cert s entry)
            (fun z' c' q' mt' ready => imageVia sel2.image (by
              have t := matchTables mt'
              rw [q'.2.1] at t
              exact (frameSymm (matchTables mt2)).trans t) ready)
          obtain ⟨m3,total3⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
              Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
                FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d))
            (seg3.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l3 c3} post3 => by
              obtain ⟨log3,_,sel3,k3,d3,z3,⟨fh,ram3,sp3,bp3⟩,mt3⟩ := post3
              have mem3 := prestrictedSpan log3 mem2
              have dma3 := pdmaSpan log3 dma2
              have f3 : Frame Inputs c2.cpu.external c3.cpu.external := by
                have t := mt3.mem
                rw [ram3] at t
                exact (frameSymm mt2.mem).trans t
              have top : HugeTop u i i stop z3 := by
                refine ⟨fh,?_,?_⟩
                · rw [sp3,rd.sp]; decide
                · rw [bp3,kp 5 (by decide) (by decide)]; exact cz.bp
              obtain ⟨m4,loop⟩ := phugeLoop (model := model) (sig := sig) he hw r.proc va hf.hs
                (stop - (i+1)) i (k := l3) (b := c3) (by have := hf.lt; omega) (top.matches mt3)
                (g2.transfer f3) sel3 dma3 mem3
              obtain ⟨m5,total5⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
                  Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧
                    DataKept b d ∧ FlowCert.DmaBacked d.cpu.external ∧
                    ∃ z, MmapPosted s u u.regs[6] z ∧ Matches z (view d))
                loop (fun {l4 c4} post4 => by
                  obtain ⟨span4,_,sel4,k4,d4,dma4,_,g4,z4,ex4,mt4⟩ := post4
                  have nb : u.regs[6] ≠ KernelObjects.Dispatch.kBlock := by
                    have := hf.lt
                    have := hf.hs
                    rw [va,Ne,addr_eq]
                    change ¬ (cursor2M i).toNat = 0x4000000000000000
                    rw [cursor2M_nat (by omega)]
                    omega
                  obtain ⟨m6,fin⟩ := pmmapFinish (model := model) (sig := sig) he r ex4 mt4 g4 sel4 dma4 nb
                  refine ⟨m6,fin.weaken ?_⟩
                  rintro l5 c5 ⟨span5,sel5,k5,d5,dma5,z5,posted,mt5⟩
                  exact ⟨(log1.map fun _ _ _ _ _ h => .inl (.inl h)).trans ((log2.map fun _ _ _ _ _ h => .inl h).trans
                      ((log3.map fun _ _ _ _ _ h => .inl (.inl h)).trans (span4.trans span5))),sel5,
                    k1.trans (k2.trans (k3.trans (k4.trans k5))),d1.trans (d2.trans (d3.trans (d4.trans d5))),
                    dma5,z5,posted,mt5⟩)
              exact ⟨_,total5⟩)
          exact ⟨_,total3⟩)
      exact ⟨_,total2⟩)
  exact ⟨_,total⟩
end

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
