import Kernel.Proofs.FamilyVmPhysMmapHuge
import Kernel.Proofs.FamilyVmMmapFreeAlloc

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr field_nat role_inside)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds cursor2M cursor2M_nat hugeUp_nat huge_aligned kept brkArea)
open Kernel.Proofs.Direct.UserMap (layoutArea)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall MappedPost)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule raxCell stateCell state_field rax_nat Reply)
open Kernel.Spec.PageTable (hugeBytes hugePageSize)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

section
variable {s : Fin 16} {x u y : View}

structure MmapReturnedV (s : Fin 16) (u : View) (v : Addr) (y z : View) : Prop where
  reply : Reply s z
  outer : memLoad z.ram 0x123ff48 64 = 0x2070b2
  live : memLoad z.ram (stateCell s) 32 = 1
  value : z.regs[0] = v
  ram : z.ram = y.ram

theorem pvalueReturnJ {v : Addr} (r : Started s 19 x u) (pc : y.pc = 0x20ba75) (sp : y.regs[4] = 0x123fec0)
    (value : y.regs[0] = v) (g : FixInv s u y.ram) :
    PRun s 8 y (MmapReturnedV s u v y) := by
  have sl := s.isLt
  refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.mmapEpilogueW pc sp value g.words)).weaken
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
theorem mmapPostedOfV {v : Addr} {z t : View} {m : Ram} (h : MmapReturnedV s u v y z) (g : FixInv s u y.ram)
    (sched : AtSchedule t) (fr : Frame Inputs z.ram m)
    (eq : t.ram = memStore m (raxCell s) v) : MmapPosted s u v t := by
  have store : Frame (offResult s) m t.ram := eq.symm ▸ storeResult s m v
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

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x u : View}

theorem pmmapFinishV {l4 : Nat} {c4 : PlatformState} {v : Addr} (he : EnvValid c6iMetalLayout e)
    (r : Started s 19 x u) (pc : (view c4).pc = 0x20ba75) (sp : (view c4).regs[4] = 0x123fec0)
    (val : (view c4).regs[0] = v) (g4 : FixInv s u c4.cpu.external)
    (sel4 : Selected w e s c4) (dma4 : FlowCert.DmaBacked c4.cpu.external)
    (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m l4 c4 (fun l d =>
      Span e sig (PMmapTick w e sig model s) l4 c4 l d ∧ Selected w e s d ∧ Kept c4 d ∧ DataKept c4 d ∧
        FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u v z ∧ Matches z (view d)) := by
  have fin := prunKept (k := l4) (sig := sig) he sel4 (Matches.refl _) (pvalueReturnJ r pc sp val g4)
    (fun z c q mt ready => imageVia sel4.image (by
      have t := matchTables mt
      rw [q.ram] at t
      exact t) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ l d =>
      Span e sig (PMmapTick w e sig model s) l4 c4 l d ∧ Selected w e s d ∧ Kept c4 d ∧ DataKept c4 d ∧
        FlowCert.DmaBacked d.cpu.external ∧ ∃ z, MmapPosted s u v z ∧ Matches z (view d))
    (fin.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l3 c3} post3 => by
      obtain ⟨log3,_,sel3,k3,d3,y2,ret,mt3⟩ := post3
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
      have v0 : (view c3).regs[0] = v := by rw [mt3.regs]; exact ret.value
      have value : (view c3).regs[0] ≠ KernelObjects.Dispatch.kBlock := by rw [v0]; exact nb
      have reply := RunGuardCold.Fresh.VisitWrite.replyPlan (sig := sig) (l := l3) he rep top ready value
        sel3.ready sel3.kernel
      refine ⟨14,(reply.history.map (Q := PMmapTick w e sig model s)
        fun _ _ _ _ _ h => .inr (.inl h)).weaken ?_⟩
      rintro l' d ⟨rlog,_,_,_,rd,kcd,kp,dk,t,atS,tram,mtd⟩
      have path := rlog.map (Q := UserMap.ReloadEvent w e sig) fun _ _ _ _ _ h =>
        (histVm (model := c3) h).step.1
      have tbl : Frame BootPT.area c3.cpu.external d.cpu.external := by
        have st : Frame BootPT.area (view c3).ram t.ram := by
          rw [tram]
          exact raxTables s _ _
        exact st.trans (matchTables mtd)
      have seld : Selected w e s d :=
        ⟨rd,kcd,sel3.system.transfer kp.regs,rd.image sel3.image tbl,kp.root.trans sel3.root,
          UserMap.ReloadEvent.memory path sel3.ready rd kp sel3.memory,by rw [dk.debugctl]; exact sel3.off⟩
      have dma3 := pdmaSpan log3 dma4
      have dmad : FlowCert.DmaBacked d.cpu.external :=
        dmaSpan (model := c3) (rlog.map fun _ _ _ _ _ h => histVm (model := c3) h) dma3
      rw [v0] at tram
      exact ⟨(log3.map fun _ _ _ _ _ h => .inl (.inl h)).trans (rlog.map fun _ _ _ _ _ h => .inr (.inl h)),
        seld,k3.trans kp,d3.trans dk,dmad,t,mmapPostedOfV ret g4 atS mt3.mem tram,mtd⟩)
  exact ⟨_,total⟩
end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {a E p k : Nat} {b : PlatformState}

def VmPostP (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) (u : View) (Q : View → Prop) (k : Nat) (b : PlatformState) : Resume.Post := fun l c =>
  Span e sig (PMmapTick w e sig model s) k b l c ∧ k ≤ l ∧ Selected w e s c ∧ Kept b c ∧
    DataKept b c ∧ FlowCert.DmaBacked c.cpu.external ∧ restricted w c.cpu.external ∧
    FixInv s u c.cpu.external ∧ ∃ z, Q z ∧ Matches z (view c)

theorem vmStepP {n : Nat} {Q : View → Prop} (he : EnvValid c6iMetalLayout e) (sel : Selected w e s b)
    (g : FixInv s u b.cpu.external) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external)
    (run : PRun s n (view b) (fun z => Q z ∧ z.ram = (view b).ram)) :
    Resume.PlanCost e sig (PMmapTick w e sig model s) n k b (VmPostP w e sig model s u Q k b) := by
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

theorem VmPostP.trans {Q R : View → Prop} {l : Nat} {c : PlatformState}
    (p : VmPostP w e sig model s u Q k b l c) {l2 : Nat} {d : PlatformState}
    (q : VmPostP w e sig model s u R l c l2 d) : VmPostP w e sig model s u R k b l2 d := by
  obtain ⟨span1,len1,_,kc,dc,_,_,_,_⟩ := p
  obtain ⟨span2,len2,seld,kd,dd,dmad,memd,gd,z,hz,mt⟩ := q
  exact ⟨span1.trans span2,by omega,seld,kc.trans kd,dc.trans dd,dmad,memd,gd,z,hz,mt⟩

theorem searchIterP {hb : Addr} {q c : Nat} (he : EnvValid c6iMetalLayout e)
    (procE : u.regs[7] = entryAddr s) (hq : q < hugePages s)
    (head : SearchHead u hb q c (view b)) (g : FixInv s u b.cpu.external)
    (sel : Selected w e s b) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b
      (VmPostP w e sig model s u (fun z => ∃ c', (c' = c+1 ∨ c' = 0) ∧ Tally u hb q c' z) k b) := by
  have push : Frame (fun p => ¬ Window 0x123fe18 200 p) b.cpu.external
      (memStore b.cpu.external 0x123feb8 (0x20b9f0 : Addr)) :=
    (pushFrame _ _).mono fun _ h hw => h (by unfold Window at hw ⊢; omega)
  have run : PRun s (3 + (22 + (1 + (9 + 4)))) (view b) (fun w' => ∃ z,
      SearchCallAt u hb q c (view b).ram z ∧ MappedPost s 35 q 0x20b9f0 z w') := by
    refine PRun.cert s ((Registry.PC.PhysicalJournal.Checked.Vm.searchCall head).bind fun z hz => ?_)
    have call : MappedCall s 0x20b9f0 z := by
      refine ⟨hz.sp,?_,by decide,?_,?_⟩
      · rw [hz.ram]; exact word64_at _ _ _
      · rw [hz.di]; exact g.words.proc.trans procE
      · rw [hz.ram]; exact (g.low push).layout
    exact (Registry.PC.PhysicalJournal.Checked.Vm.hugeMappedJ call hz.pc hz.va hq).weaken fun w' p => ⟨z,hz,p⟩
  have seg := prunSel (k := k) (sig := sig) he sel run
    (fun z c qz mt ready => by
      obtain ⟨z0,hz,p⟩ := qz
      have fz : Frame BootPT.area b.cpu.external z0.ram := by rw [hz.ram]; exact pushTables _ _
      exact imageVia sel.image ((fz.trans (p.frame.mono fun _ h hw => by
        unfold BootPT.area at h; unfold Window at hw; omega)).trans (matchTables mt)) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed
    (S := fun _ => VmPostP w e sig model s u (fun z => ∃ c', (c' = c+1 ∨ c' = 0) ∧ Tally u hb q c' z) k b)
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l1 c1} post => by
      obtain ⟨log1,len1,sel1,k1,d1,w1,⟨z,hz,p⟩,mt1⟩ := post
      have mem1 := prestrictedSpan log1 mem
      have dma1 := pdmaSpan log1 dma
      have gz : FixInv s u z.ram := by rw [hz.ram]; exact g.low push
      have gw : FixInv s u w1.ram := gz.low (p.frame.mono fun _ h hw => h (by unfold Window at hw ⊢; omega))
      have g1 : FixInv s u c1.cpu.external := gw.transfer mt1.mem
      have first : VmPostP w e sig model s u (fun z' => z' = view c1) k b l1 c1 :=
        ⟨log1.map fun _ _ _ _ _ h => .inl (.inl h),by omega,sel1,k1,d1,dma1,mem1,g1,view c1,rfl,Matches.refl _⟩
      have keep (r : Nat) (hr : r < 32) (no : r ∉ [0,1,2,4,6,7]) : (view c1).regs[r] = z.regs[r] := by
        rw [mt1.regs]; exact p.regs r hr no
      have pc1 : (view c1).pc = 0x20b9f0 := by rw [mt1.pc]; exact p.pc
      have sp1 : (view c1).regs[4] = 0x123fec0 := by rw [mt1.regs]; exact p.sp
      have bp1 := (keep 5 (by decide) (by decide)).trans hz.bp
      have bx1 := (keep 3 (by decide) (by decide)).trans hz.bx
      have size1 := (keep 13 (by decide) (by decide)).trans hz.size
      have edge1 := (keep 15 (by decide) (by decide)).trans hz.edge
      have ax1 : (view c1).regs[0] = if Kernel.Proofs.Direct.SlotModel.UserAlloc.emptyAt z.ram s 35 q then 0 else 1 := by
        rw [mt1.regs]; exact p.ax
      cases hE : Kernel.Proofs.Direct.SlotModel.UserAlloc.emptyAt z.ram s 35 q
      · rw [hE] at ax1
        have st := vmStepP (model := model) (sig := sig) (k := l1) (u := u) he sel1 g1 dma1 mem1
          (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.tallyUsed (q := q) pc1 (by simpa using ax1)
            sp1 bp1 bx1 size1 edge1))
        exact ⟨_,st.weaken fun {l2 c2} p2 => first.trans (by
          obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,t2,mt2⟩ := p2
          exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,⟨0,.inr rfl,t2⟩,mt2⟩)⟩
      · rw [hE] at ax1
        have st := vmStepP (model := model) (sig := sig) (k := l1) (u := u) he sel1 g1 dma1 mem1
          (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.tallyFree (q := q) (c := c) pc1 (by simpa using ax1)
            sp1 bp1 bx1 ((keep 14 (by decide) (by decide)).trans hz.run) size1 edge1))
        exact ⟨_,st.weaken fun {l2 c2} p2 => first.trans (by
          obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,t2,mt2⟩ := p2
          exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,⟨c+1,.inl rfl,t2⟩,mt2⟩)⟩)
  exact ⟨_,total⟩

theorem searchLoopP (he : EnvValid c6iMetalLayout e) (procE : u.regs[7] = entryAddr s)
    (nz : Direct.UserAlloc.hugeUp u.regs[2] ≠ 0) :
    ∀ (r q c : Nat) {k : Nat} {b : PlatformState}, hugePages s = q + 1 + r → c ≤ q →
      SearchHead u (bump (hugeBytes s)) q c (view b) → FixInv s u b.cpu.external → Selected w e s b →
      FlowCert.DmaBacked b.cpu.external → restricted w b.cpu.external →
      ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b (VmPostP w e sig model s u (SearchOut s u) k b) := by
  intro r
  induction r with
  | zero =>
    intro q c k b eq hc head g sel dma mem
    obtain ⟨m,first⟩ := searchIterP (model := model) (k := k) (sig := sig) he procE (by omega) head g sel dma mem
    obtain ⟨m2,total⟩ := RunGuardCold.Cost.bindIndexed
      (S := fun _ => VmPostP w e sig model s u (SearchOut s u) k b) first (fun {l c1} post => by
        have p1 := post
        obtain ⟨_,_,sel1,_,_,dma1,mem1,g1,z,⟨c',hc',t⟩,mt⟩ := post
        have t1 := t.matches mt
        have le : c' ≤ q + 1 := by rcases hc' with h | h <;> omega
        by_cases eqs : bump (c' * 0x200000) = Direct.UserAlloc.hugeUp u.regs[2]
        · have pos : 0 < c' := by
            rcases Nat.eq_zero_or_pos c' with h | h
            · subst h; exact (nz (by simpa [bump] using eqs.symm)).elim
            · exact h
          have st := vmStepP (model := model) (sig := sig) (k := l) (u := u) he sel1 g1 dma1 mem1
            (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.searchFound t1 eqs))
          exact ⟨_,st.weaken fun {l2 c2} p2 => p1.trans (by
            obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,f2,mt2⟩ := p2
            exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,.inl ⟨q,c',pos,le,by omega,eqs,f2⟩,mt2⟩)⟩
        · have nlt : ¬ (cursor2M (q+1)).toNat < (bump (hugeBytes s) + 0x200000000#64).toNat := by
            rw [edgeLt s (by omega)]; omega
          have st := vmStepP (model := model) (sig := sig) (k := l) (u := u)
            (Q := fun z => z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = 0xfffffffffffffff4)
            he sel1 g1 dma1 mem1
            (PRun.cert s ((Registry.PC.PhysicalJournal.Checked.Vm.searchMiss t1 eqs nlt).weaken
              fun z2 h2 => ⟨⟨h2.1,h2.2.1,h2.2.2.1⟩,h2.2.2.2⟩))
          exact ⟨_,st.weaken fun {l2 c2} p2 => p1.trans (by
            obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,f2,mt2⟩ := p2
            exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,.inr f2,mt2⟩)⟩)
    exact ⟨_,total⟩
  | succ r ih =>
    intro q c k b eq hc head g sel dma mem
    obtain ⟨m,first⟩ := searchIterP (model := model) (k := k) (sig := sig) he procE (by omega) head g sel dma mem
    obtain ⟨m2,total⟩ := RunGuardCold.Cost.bindIndexed
      (S := fun _ => VmPostP w e sig model s u (SearchOut s u) k b) first (fun {l c1} post => by
        have p1 := post
        obtain ⟨_,_,sel1,_,_,dma1,mem1,g1,z,⟨c',hc',t⟩,mt⟩ := post
        have t1 := t.matches mt
        have le : c' ≤ q + 1 := by rcases hc' with h | h <;> omega
        by_cases eqs : bump (c' * 0x200000) = Direct.UserAlloc.hugeUp u.regs[2]
        · have pos : 0 < c' := by
            rcases Nat.eq_zero_or_pos c' with h | h
            · subst h; exact (nz (by simpa [bump] using eqs.symm)).elim
            · exact h
          have st := vmStepP (model := model) (sig := sig) (k := l) (u := u) he sel1 g1 dma1 mem1
            (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.searchFound t1 eqs))
          exact ⟨_,st.weaken fun {l2 c2} p2 => p1.trans (by
            obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,f2,mt2⟩ := p2
            exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,z2,.inl ⟨q,c',pos,le,by omega,eqs,f2⟩,mt2⟩)⟩
        · have lt : (cursor2M (q+1)).toNat < (bump (hugeBytes s) + 0x200000000#64).toNat := by
            rw [edgeLt s (by omega)]; omega
          have st := vmStepP (model := model) (sig := sig) (k := l) (u := u) he sel1 g1 dma1 mem1
            (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.searchNext t1 eqs lt))
          obtain ⟨m3,total3⟩ := RunGuardCold.Cost.bindIndexed
            (S := fun _ => VmPostP w e sig model s u (SearchOut s u) k b) st (fun {l2 c2} p2 => by
              have q2 := p2
              obtain ⟨_,_,sel2,_,_,dma2,mem2,g2,z2,h2,mt2⟩ := p2
              obtain ⟨m4,rest⟩ := ih (q+1) c' (k := l2) (b := c2) (by omega) le (h2.matches mt2) g2 sel2 dma2 mem2
              exact ⟨m4,rest.weaken fun {l3 c3} p3 => p1.trans (q2.trans p3)⟩)
          exact ⟨_,total3⟩)
    exact ⟨_,total⟩

theorem freeMapP {Q : View → Prop} {n : Nat} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (procE : u.regs[7] = entryAddr s) (hp : p < hugePages s)
    (head : FreeHead a E p (view b)) (g : FixInv s u b.cpu.external)
    (sel : Selected w e s b) (dma : FlowCert.DmaBacked b.cpu.external)
    (mem : restricted w b.cpu.external)
    (back : ∀ {y : View}, y.pc = 0x20ba36 → y.regs[0] = 0 → y.regs[4] = 0x123fec0 →
      y.regs[5] = 0x123ff10 → y.regs[12] = cursor2M p → y.regs[13] = cursor2M a →
      y.regs[3] = cursor2M E → Registry.PC.PhysicalJournal.Cert n y (fun z => Q z ∧ z.ram = y.ram)) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b (PHugeNext w e sig model s u Q k b) := by
  have seg := prunSel (k := k) (sig := sig) he sel
    (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.freeCallJ head))
    (fun z c q mt ready => imageVia sel.image ((pushTables _ (0x20ba36 : Addr)).trans (by
      have t := matchTables mt
      rw [q.ram] at t
      exact t)) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PHugeNext w e sig model s u Q k b)
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l c} post => by
      obtain ⟨log1,len1,selc,kc,dc,z,q,mt⟩ := post
      have memc := prestrictedSpan log1 mem
      have dmac := pdmaSpan log1 dma
      have fc : Frame Inputs (memStore b.cpu.external 0x123feb8 (0x20ba36 : Addr)) c.cpu.external := by
        have t := mt.mem
        rw [q.ram] at t
        exact t
      have gc : FixInv s u c.cpu.external :=
        (g.low ((pushFrame _ _).mono fun _ h hw => h (by unfold Window at hw ⊢; omega))).transfer fc
      have call : MappedCall s 0x20ba36 (view c) := by
        refine ⟨?_,?_,by decide,?_,gc.layout⟩
        · rw [mt.regs]; exact q.sp
        · exact (fc.load (stackInside (by decide) (by decide))).trans (word64_at _ _ _)
        · rw [mt.regs,q.di]; exact g.words.proc.trans procE
      have ip : c.cpu.RIP = 0x207930 := by
        show (view c).pc = _
        rw [mt.pc]; exact q.pc
      have va : c.cpu.GPR[6] = cursor2M p := by
        show (view c).regs[6] = _
        rw [mt.regs]; exact q.va
      have map := selc.mapHugeCheckedPhysS (model := model) (k := l) (sig := sig) he dmac call ip va hp memc
      obtain ⟨m2,total2⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PHugeNext w e sig model s u Q k b)
        (map.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inr (.inr (.inr ⟨_,_,h⟩))) (fun {l2 d} post2 => by
          obtain ⟨span2,len2,memd,_,_,_,seld,dmad,kd,dd,live⟩ := post2
          have gd : FixInv s u d.cpu.external := gc.mappedHuge hw hp live.frame live.layout
          have keep (r : Nat) (hr : r < 32) (no : r ∉ [0,1,2,4,6,7,8]) : (view d).regs[r] = z.regs[r] := by
            rw [live.regs r hr no,mt.regs]
          have cert := back live.pc live.ax live.sp
            ((keep 5 (by decide) (by decide)).trans q.bp) ((keep 12 (by decide) (by decide)).trans q.page)
            ((keep 13 (by decide) (by decide)).trans q.start) ((keep 3 (by decide) (by decide)).trans q.stop)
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

theorem freeLoopP (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (procE : u.regs[7] = entryAddr s) (hs : E ≤ hugePages s) :
    ∀ (r p : Nat) {k : Nat} {b : PlatformState}, E = p + 1 + r →
      FreeHead a E p (view b) → FixInv s u b.cpu.external → Selected w e s b →
      FlowCert.DmaBacked b.cpu.external → restricted w b.cpu.external →
      ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b
        (PHugeNext w e sig model s u (RunExit a) k b) := by
  have hb := hugePages_bound s
  intro r
  induction r with
  | zero =>
    intro p k b eq head g sel dma mem
    exact freeMapP he hw procE (by omega) head g sel dma mem
      (fun pc ax h4 _ h12 h13 h3 => (Registry.PC.PhysicalJournal.Checked.Vm.freeLeave pc ax h4 h12 h13 h3
        (by omega) (by omega) (by omega)).weaken fun _ q => ⟨⟨q.1,q.2.1,q.2.2.1⟩,q.2.2.2⟩)
  | succ r ih =>
    intro p k b eq head g sel dma mem
    obtain ⟨m1,first⟩ := freeMapP (model := model) (k := k) (sig := sig) (Q := FreeHead a E (p+1))
      he hw procE (by omega) head g sel dma mem
      (fun pc ax h4 h5 h12 h13 h3 => Registry.PC.PhysicalJournal.Checked.Vm.freeNext pc ax h4 h5 h12 h13 h3
        (by omega) (by omega))
    obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed
      (S := fun _ => PHugeNext w e sig model s u (RunExit a) k b) first (fun {l c} post => by
        obtain ⟨span1,len1,selc,kc,dc,dmac,memc,gc,z,hz,mt⟩ := post
        obtain ⟨m2,rest⟩ := ih (p+1) (k := l) (b := c) (by omega) (hz.matches mt) gc selc dmac memc
        refine ⟨m2,rest.weaken ?_⟩
        rintro l2 d ⟨span2,len2,seld,kd,dd,dmad,memd,gd,z2,q2,mt2⟩
        exact ⟨span1.trans span2,by omega,seld,kc.trans kd,dc.trans dd,dmad,memd,gd,z2,q2,mt2⟩)
    exact ⟨_,total⟩

end

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState} {x u : View}

def FreeDoneP (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) (u : View) (k : Nat) (b : PlatformState) : Resume.Post := fun l d =>
  Span e sig (PMmapTick w e sig model s) k b l d ∧ Selected w e s d ∧ Kept b d ∧ DataKept b d ∧
    FlowCert.DmaBacked d.cpu.external ∧ ∃ z v, MmapPosted s u v z ∧ Matches z (view d)

theorem pfreeEnd {v : Addr} {l : Nat} {c : PlatformState} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e) (r : Started s 19 x u)
    (pre : VmPostP w e sig model s u Q k b l c)
    (exit : ∀ z, Q z → z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = v)
    (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m l c (FreeDoneP w e sig model s u k b) := by
  obtain ⟨span,_,sel,kc,dc,dma,_,g,z,qz,mt⟩ := pre
  obtain ⟨pc,sp,val⟩ := exit z qz
  obtain ⟨m,fin⟩ := pmmapFinishV (model := model) (sig := sig) (l4 := l) he r (by rw [mt.pc]; exact pc)
    (by rw [mt.regs]; exact sp) (by rw [mt.regs]; exact val) g sel dma nb
  refine ⟨m,fin.weaken ?_⟩
  rintro l5 c5 ⟨span5,sel5,k5,d5,dma5,z5,posted,mt5⟩
  exact ⟨span.trans span5,sel5,kc.trans k5,dc.trans d5,dma5,z5,v,posted,mt5⟩

theorem pfreeBody {ec : Nat} (he : EnvValid c6iMetalLayout e) (hw : valid w) (sel : Selected w e s b)
    (r : Started s 19 x u) (mt0 : Matches u (view b)) (imgX : UserState.Image x.ram)
    (ar : Arena s x.ram) (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external)
    (hf : FreeFits s x)
    (entry : ∀ {y : View}, MmapPro u y → Registry.PC.PhysicalJournal.Cert ec y (MmapHugeAt u)) :
    ∃ m, Resume.PlanCost e sig (PMmapTick w e sig model s) m k b (FreeDoneP w e sig model s u k b) := by
  have more := r.extra rfl
  have pc : u.pc = 0x201190 := r.pc
  have start : PRun s (26 + (ec + ((3 + 17) + 14))) u (fun z => ∃ y,
      HugeBackWithFramePointer u (bump (hugeBytes s)) y ∧ SearchHead u (bump (hugeBytes s)) 0 0 z ∧ z.ram = y.ram) := by
    refine (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.mmapPro pc r.sp r.ret
      (by rw [r.second]; exact hf.len) (by rw [more.1]; exact hf.anon))).bind fun y hp => ?_
    refine (PRun.cert s (entry hp)).bind fun y1 h1 => ?_
    refine (phugeBackJB h1 r.proc (r.arena ar).layout).bind fun y2 h2 => ?_
    exact (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.searchEntry h2 (by rw [more.1]; exact hf.nf)
      (by rw [r.second]; exact hf.fit) hf.room)).weaken fun z c => ⟨y2,h2,c.1,c.2⟩
  have imgU := imgX.frame r.protected
  have seg := prunKept (k := k) (sig := sig) he sel mt0 start
    (fun z c q mt ready => by
      obtain ⟨y,hb,_,ram⟩ := q
      refine imageVia ?_ (matchTables mt) ready
      rw [ram]
      exact imgU.frame (protectedScratch hb.frame))
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
    (seg.map (Q := PMmapTick w e sig model s) fun _ _ _ _ _ h => .inl (.inl h)) (fun {l1 c1} post => by
      obtain ⟨log1,_,sel1,k1,d1,z,⟨y,hb,sh,ram⟩,mt1⟩ := post
      have mem1 := prestrictedSpan log1 mem
      have dma1 := pdmaSpan log1 dma
      have gz : FixInv s u z.ram := by rw [ram]; exact freeStart r (by exact ar) hb
      have g1 : FixInv s u c1.cpu.external := gz.transfer mt1.mem
      have first : VmPostP w e sig model s u (fun z' => z' = view c1) k b l1 c1 :=
        ⟨log1.map fun _ _ _ _ _ h => .inl (.inl h),by omega,sel1,k1,d1,dma1,mem1,g1,view c1,rfl,
          Matches.refl _⟩
      obtain ⟨nz,one⟩ := freeFacts (s := s) (n := u.regs[2]) (by rw [r.second]; exact hf.fit)
        (by rw [r.second]; exact hf.big)
      obtain ⟨m2,loop⟩ := searchLoopP (model := model) (sig := sig) he r.proc nz (hugePages s - 1) 0 0
        (k := l1) (b := c1) (by omega) (Nat.le_refl 0) (sh.matches mt1) g1 sel1 dma1 mem1
      obtain ⟨m3,total3⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
        loop (fun {l2 c2} post2 => by
          have p2 := first.trans post2
          obtain ⟨sp2,lo2,sel2,k2,dd2,dma2,mem2,g2,z2,out,mt2⟩ := post2
          rcases out with ⟨q,c,pos,le,hq,eqs,f⟩ | miss
          · have hq16 : q < 16384 := by have := hugePages_bound s; omega
            have f2 : SearchFound u q (view c2) :=
              ⟨by rw [mt2.pc]; exact f.pc,by rw [mt2.regs]; exact f.sp,by rw [mt2.regs]; exact f.bp,
                by rw [mt2.regs]; exact f.bx,by rw [mt2.regs]; exact f.size⟩
            have st := vmStepP (model := model) (sig := sig) (k := l2) (u := u) he sel2 g2 dma2 mem2
              (PRun.cert s (Registry.PC.PhysicalJournal.Checked.Vm.foundEntry f2 eqs pos le hq16))
            obtain ⟨m4,total4⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
              st (fun {l3 c3} post3 => by
                have p3 := p2.trans post3
                obtain ⟨_,_,sel3,_,_,dma3,mem3,g3,z3,fh,mt3⟩ := post3
                obtain ⟨m5,loop2⟩ := freeLoopP (model := model) (sig := sig) (a := q+1-c) he hw r.proc
                  (E := q+1) (by omega) (c-1) (q+1-c) (k := l3) (b := c3) (by omega) (fh.matches mt3)
                  g3 sel3 dma3 mem3
                obtain ⟨m6,total6⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => FreeDoneP w e sig model s u k b)
                  loop2 (fun {l4 c4} post4 => by
                    have nb : cursor2M (q+1-c) ≠ KernelObjects.Dispatch.kBlock := by
                      rw [Ne,addr_eq]
                      change ¬ (cursor2M (q+1-c)).toNat = 0x4000000000000000
                      rw [cursor2M_nat (by omega)]
                      omega
                    exact pfreeEnd (v := cursor2M (q+1-c)) he r (p3.trans post4) (fun _ x => x) nb)
                exact ⟨_,total6⟩)
            exact ⟨_,total4⟩
          · exact pfreeEnd (v := 0xfffffffffffffff4)
              (Q := fun z => z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = 0xfffffffffffffff4)
              he r (first.trans (⟨sp2,lo2,sel2,k2,dd2,dma2,mem2,g2,z2,miss,mt2⟩ :
                VmPostP w e sig model s u
                  (fun z => z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = 0xfffffffffffffff4)
                  l1 c1 l2 c2)) (fun _ x => x) enomem_ne)
      exact ⟨_,total3⟩)
  exact ⟨_,total⟩
end

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
