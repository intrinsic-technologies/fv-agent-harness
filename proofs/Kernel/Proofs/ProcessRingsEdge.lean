import Kernel.Proofs.ProcessRingsWindow
import Kernel.Proofs.ProcessRingsUser

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ProcessRings
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

variable {s : TraceStates} {k n m N : Nat} {p q : Rings.Pipe}

structure PutAt (s : TraceStates) (t : Nat) (p : Rings.Pipe) : Prop where
  cpl : (s t).cpu.CPL = 0
  rip : (s t).cpu.RIP = 0x2028a2
  put : Put s t p

structure RaiseAt (s : TraceStates) (t : Nat) (p : Rings.Pipe) : Prop where
  cpl : (s t).cpu.CPL = 0
  rip : (s t).cpu.RIP = 0x2028b4
  reg : (s t).cpu.GPR[0].toNat = (Rings.base p + 16).toNat
  raise : Raise s t p

def ConsumeSite (s : TraceStates) (t : Nat) : Prop :=
  (s t).cpu.CPL = 0 ∧ ((s t).cpu.RIP = 0x20265b ∨ (s t).cpu.RIP = 0x202660)

def RowEdge (Consume : Nat → Rings.Pipe → Prop) (s : TraceStates) (k n : Nat) : Prop :=
  ∀ p, Rings.live s k p (n+1) →
    (Quiet s (k+n) p ∧ ¬ HeadSite s (k+n) p) ∨ PutAt s (k+n) p ∨ RaiseAt s (k+n) p ∨
    (ConsumeSite s (k+n) ∧ Consume (k+n) p)

def ConsumeTick (s : TraceStates) (k n : Nat) (p : Rings.Pipe) : Prop :=
  (Quiet s (k+n) p ∧ ¬ HeadSite s (k+n) p) ∨
  (HeadSite s (k+n) p ∧ ∃ e, Advance s (k+n) p e) ∨
  (¬ HeadSite s (k+n) p ∧ (s (k+n)).cpu.GPR[12].toNat = (Rings.base p + 16).toNat ∧
    ∃ j e, Open s k p j n e ∧ Lower s (k+n) p e)

theorem Completed.mono {j : Nat} (h : Completed s k p j N) (le : m ≤ N) : Completed s k p j m := by
  obtain ⟨c,lt,inner,close⟩ := h
  exact ⟨c,lt,fun u lo hi hu => inner u lo hi (Nat.le_trans hu le),
    fun hc => close (Nat.le_trans hc le)⟩

theorem count_word_inj (h : (Rings.base p + 16).toNat = (Rings.base q + 16).toNat) : p = q := by
  have hp := base_nat p
  have hq := base_nat q
  have := p.isLt
  have := q.isLt
  rw [show Rings.base p + 16 = Rings.base p + BitVec.ofNat 64 16 from rfl,
    show Rings.base q + 16 = Rings.base q + BitVec.ofNat 64 16 from rfl,
    add_nat _ 16 (by omega), add_nat _ 16 (by omega), hp, hq] at h
  exact Fin.ext (by omega)

theorem ticks_of_edges_before {Consume : Nat → Rings.Pipe → Prop}
    (edges : ∀ m < n, (s (k+m)).cpu.CPL ≠ 3 → RowEdge Consume s k m)
    (consume : ∀ m < n, ∀ p, Rings.live s k p (m+1) → ConsumeSite s (k+m) → Consume (k+m) p →
      ConsumeTick s k m p)
    (complete : ∀ j < n, ∀ p, Consume (k+j) p → HeadSite s (k+j) p → Completed s k p j (n-1)) :
    ∀ m < n, (s (k+m)).cpu.CPL ≠ 3 → Ticks s k m := by
  intro m hm kernel
  have done : ∀ p, Rings.live s k p (m+1) → ∀ j < m, HeadSite s (k+j) p → Completed s k p j m := by
    intro p live j hj site
    have hjn : j < n := Nat.lt_trans hj hm
    have livej : Rings.live s k p (j+1) := live_mono (Nat.succ_le_succ (Nat.le_of_lt hj)) live
    have cpl : (s (k+j)).cpu.CPL ≠ 3 := by rw [site.1]; decide
    rcases edges j hjn cpl p livej with ⟨_,no⟩ | put | raise | ⟨_,ctx⟩
    · exact (no site).elim
    · have := put.rip.symm.trans site.2.1
      exact absurd this (by decide)
    · have := raise.rip.symm.trans site.2.1
      exact absurd this (by decide)
    · exact (complete j hjn p ctx site).mono (by omega)
  have tick : ∀ p, Rings.live s k p (m+1) →
      Tick s k m p ∧ (Rings.changed s k m p →
        ((s (k+m)).cpu.RIP = 0x2028b4 ∧ (s (k+m)).cpu.GPR[0].toNat = (Rings.base p + 16).toNat) ∨
        ((s (k+m)).cpu.RIP ≠ 0x2028b4 ∧
          (s (k+m)).cpu.GPR[12].toNat = (Rings.base p + 16).toNat)) := by
    intro p live
    have closedAt : RingSite s (k+m) → Closed s k p m :=
      closed_of_site (done p live)
    rcases edges m hm kernel p live with ⟨qt,no⟩ | put | raise | ⟨site,ctx⟩
    · exact ⟨.quiet no qt,fun ch => (ch.2 qt.cnt.symm).elim⟩
    · have no : ¬ HeadSite s (k+m) p := fun h => absurd (put.rip.symm.trans h.2.1) (by decide)
      exact ⟨.put no (closedAt ⟨put.cpl,.inl put.rip⟩) put.put,
        fun ch => (ch.2 put.put.cnt.symm).elim⟩
    · have no : ¬ HeadSite s (k+m) p := fun h => absurd (raise.rip.symm.trans h.2.1) (by decide)
      exact ⟨.raise no (closedAt ⟨raise.cpl,.inr (.inl raise.rip)⟩) raise.raise,
        fun _ => .inl ⟨raise.rip,raise.reg⟩⟩
    · rcases consume m hm p live site ctx with ⟨qt,no⟩ | ⟨hs,e,adv⟩ | ⟨no,reg,j,e,o,low⟩
      · exact ⟨.quiet no qt,fun ch => (ch.2 qt.cnt.symm).elim⟩
      · exact ⟨.advance hs (closedAt ⟨hs.1,.inr (.inr hs.2.1)⟩) adv,
          fun ch => (ch.2 adv.cnt.symm).elim⟩
      · refine ⟨.lower no o low,fun _ => .inr ⟨fun h => ?_,reg⟩⟩
        rcases site.2 with r | r <;> rw [r] at h <;> exact absurd h (by decide)
  refine ⟨fun p live => (tick p live).1,fun p q hp hq => ?_⟩
  rcases (tick p hp.1).2 hp with ⟨rp,ap⟩ | ⟨rp,ap⟩ <;>
    rcases (tick q hq.1).2 hq with ⟨rq,aq⟩ | ⟨rq,aq⟩
  · exact count_word_inj (ap.symm.trans aq)
  · exact (rq rp).elim
  · exact (rp rq).elim
  · exact count_word_inj (ap.symm.trans aq)

end Kernel.Proofs.Direct.ProcessRings
