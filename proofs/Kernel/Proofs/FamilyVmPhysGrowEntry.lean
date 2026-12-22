import Kernel.Proofs.FamilyVmPhysGrowLoop
import Kernel.Proofs.FamilyVmPhysEntry
import Kernel.Proofs.FamilyVmMmapSmallBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat indexOf4K BrkBounds)
open Kernel.Proofs.Direct.UserMap (MapCaller)
open SlotModel.UserAlloc.Brk (grows allowed oldTop newTop saveRequest stack_scratch old_top new_top Top
  guardCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {k : Nat} {b : PlatformState}

theorem pgrowPrefixJ {x u : View} (r : Started s 18 x u) (g : grows s u) :
    PRun s 26 u (GrowCall s u (oldTop s u) 0x2010fa (saveRequest u)) := by
  have gc : guardCost u = 14 := by
    unfold guardCost
    rw [ite_eq_left g.1.2]
  have guard := Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.check r.pc r.proc r.sp
  rw [ite_eq_left g.1,gc] at guard
  refine (PRun.cert s guard).bind (m := 12) fun y h => ?_
  have pages := Registry.PC.PhysicalJournal.Checked.SlotModel.UserAlloc.Brk.round h
  rw [ite_eq_right (show ¬ (newTop u).toNat ≤ (oldTop s u).toNat by have := g.2; omega)] at pages
  exact (PRun.cert s pages).bind (m := 4) fun _ p => .cert s (Registry.PC.PhysicalJournal.Checked.Vm.growEnter p)

omit [Kernel.Proofs.NetworkConfig] in
theorem tablesUp (u : View) (v : Addr) :
    Frame BootPT.area u.ram (memStore (saveRequest u) 0x123fed8 v) := by
  have save : Frame (fun p => ¬ Window 0x123fe18 256 p) u.ram (saveRequest u) := by
    refine Frame.afterWrite _ _ _ (stack_scratch u) (by decide) ?_
    intro p hp lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window at hp
    omega
  exact (save.mono fun _ h => by unfold BootPT.area at h; unfold Window; omega).trans (stackTables v)

def PGrowEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) (u : View) (k : Nat) (b : PlatformState) : Resume.Post := fun l c =>
  allowed s u ∧ PGrowDone w e sig model s u k b l c

theorem pgrowEntry {x u : View} (he : EnvValid c6iMetalLayout e) (hw : valid w) (sel : Selected w e s b)
    (r : Started s 18 x u) (mt0 : Matches u (view b)) (a : Arena s x.ram)
    (bb : BrkBounds x.ram s) (g : grows s (argView x))
    (dma : FlowCert.DmaBacked b.cpu.external) (mem : restricted w b.cpu.external) :
    ∃ m, Resume.PlanCost e sig (PGrowTick w e sig model s) m k b (PGrowEnd w e sig model s u k b) := by
  have start := pgrowPrefixJ r ((growsAt r).mpr g)
  have seg := prunKept (k := k) (sig := sig) he sel mt0 start
    (fun z c q mt ready => by
      have t := matchTables mt
      rw [q.ram] at t
      exact imageVia sel.image ((frameSymm (matchTables mt0)).trans ((tablesUp u 0x2010fa).trans t)) ready)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PGrowEnd w e sig model s u k b)
    (seg.map (Q := PGrowTick w e sig model s) fun _ _ _ _ _ h => .inl h) (fun {l c} post => by
      obtain ⟨log1,len1,sel1,k1,d1,z,q,mt⟩ := post
      have gu := (growsAt r).mpr g
      have bu := r.brk bb
      have old := old_top bu
      have new := new_top bu gu.1
      have oa := old.addr
      have na := new.addr
      have ob := old.bound
      have nb := new.bound
      have lt := gu.2
      have hi : indexOf4K (oldTop s u) < 16384 := by omega
      have le : indexOf4K (oldTop s u) + 1 ≤ indexOf4K (newTop u) := by omega
      have hv : oldTop s u = cursor4K (indexOf4K (oldTop s u)) := old.cursor
      have mem1 := prestrictedSpan log1 mem
      have dma1 := pdmaSpan log1 dma
      have fc : Frame Inputs (memStore (saveRequest u) 0x123fed8 (0x2010fa : Addr)) c.cpu.external := by
        have t := mt.mem
        rw [q.ram] at t
        exact t
      have g1 : GrowInv s u c.cpu.external := ((growStart (r.arena a)).push 0x2010fa).transfer fc
      have caller : MapCaller s (cursor4K (indexOf4K (oldTop s u))) 0x123fed8 0x2010fa (view c) := by
        refine ⟨⟨⟨?_,?_,by decide,by decide,?_,by decide,g1.layout,sel1.image.slots s⟩,?_,?_,by decide,
          sel1.memory.slots s⟩,SlotModel.UserAlloc.smallCursor hi,?_⟩
        · rw [mt.regs,← hv]; exact q.arg
        · rw [mt.regs]; exact q.sp
        · exact (fc.load (stackInside (by decide) (by decide))).trans (word64_at _ _ _)
        · rw [mt.pc]; exact q.pc
        · rw [mt.regs]; exact q.di
        · rw [cursor4K_nat (by omega)]; omega
      have map := sel1.mapCheckedPhysS (model := model) (k := l) (sig := sig) he dma1 caller mem1
      obtain ⟨m2,total2⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PGrowEnd w e sig model s u k b)
        (map.map (Q := PGrowTick w e sig model s) fun _ _ _ _ _ h => .inr (.inr ⟨_,h⟩)) (fun {l2 d} post2 => by
          obtain ⟨span2,len2,memd,_,_,_,seld,dmad,kd,dd,live⟩ := post2
          have gd : GrowInv s u d.cpu.external := g1.mapped hw hi live.frame live.layout
          have keep (r' : Nat) (hr : r' < 32) (no : r' ∉ [0,1,2,4,6,7,8]) :
              (view d).regs[r'] = z.regs[r'] := by
            rw [live.regs r' hr no,mt.regs]
          have regs : GrowRegs s u (view d) :=
            ⟨(keep 5 (by decide) (by decide)).trans q.bp,(keep 3 (by decide) (by decide)).trans q.proc,
              (keep 14 (by decide) (by decide)).trans q.future,
              (keep 15 (by decide) (by decide)).trans q.prior⟩
          have first := Registry.PC.PhysicalJournal.Checked.Vm.growFirst (s := s) (x := u) live.pc
            (by rw [live.sp]; decide) live.result regs
          have seg2 := prunKept (k := l2) (sig := sig) he seld (Matches.refl _)
            (PRun.cert s first) (fun z' c' q' mt' ready => imageVia seld.image (by
              have t := matchTables mt'
              rw [q'.2] at t
              exact t) ready)
          obtain ⟨m3,total3⟩ := RunGuardCold.Cost.bindIndexed (S := fun _ => PGrowEnd w e sig model s u k b)
            (seg2.map (Q := PGrowTick w e sig model s) fun _ _ _ _ _ h => .inl h) (fun {l3 c3} post3 => by
              obtain ⟨log3,len3,sel3,k3,d3,z3,q3,mt3⟩ := post3
              have f3 : Frame Inputs d.cpu.external c3.cpu.external := by
                have t := mt3.mem
                rw [q3.2] at t
                exact t
              have head : GrowHead s u (cursor4K (indexOf4K (oldTop s u))) (view c3) := by
                rw [← hv]
                exact q3.1.matches mt3
              obtain ⟨m4,loop⟩ := pgrowLoop (model := model) (sig := sig) he hw new.cursor
                (by omega) _ (indexOf4K (oldTop s u)) (k := l3) (b := c3) rfl le head (gd.transfer f3)
                sel3 (pdmaSpan log3 dmad) (prestrictedSpan log3 memd)
              refine ⟨m4,loop.weaken ?_⟩
              rintro l4 c4 ⟨span4,len4,sel4,k4,d4,dma4,mem4,g4,at4⟩
              exact ⟨gu.1,((log1.map fun _ _ _ _ _ h => .inl h).trans
                ((span2.map fun _ _ _ _ _ h => .inr (.inr ⟨_,h⟩)).trans
                  ((log3.map fun _ _ _ _ _ h => .inl h).trans span4))),by omega,sel4,
                k1.trans (kd.trans (k3.trans k4)),d1.trans (dd.trans (d3.trans d4)),dma4,mem4,g4,at4⟩)
          exact ⟨_,total3⟩)
      exact ⟨_,total2⟩)
  exact ⟨_,total⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
