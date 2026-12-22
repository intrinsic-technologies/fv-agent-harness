import Kernel.Proofs.PrepMapFacts

namespace Kernel.Proofs.Direct.PrepMap

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {l : Loader} {w : InitialWorld} {env : PlatformEnv} {m : Ram}
variable {e f : Entry} {i j : Nat} {r : PhysRange}

structure Scan where
  last : Nat
  conventional : Nat
  low : Bool
  high : Bool

def Scan.start : Scan := ⟨0,0,false,false⟩

def Scan.advance (s : Scan) (e : Entry) : Scan :=
  let stop := e.1.base.toNat + e.1.size
  if e.2 = 1 then
    { last := stop
      conventional := if e.1.base = 0 then e.1.size else s.conventional
      low := if 0x100001 ≤ e.1.base.toNat then s.low
        else if 0x40000000 ≤ stop then true else s.low
      high := if 0x100000001 ≤ e.1.base.toNat then s.high
        else if 0x3fffffffff < stop then true else s.high }
  else { s with last := stop }

structure Scan.Seen (l : Loader) (i : Nat) (s : Scan) : Prop where
  lastBound : s.last < 2^64
  convBound : s.conventional < 2^64
  next : ∀ {j e}, i ≤ j → l.entries[j]? = some e → s.last ≤ e.1.base.toNat
  zero : ∀ {j e}, j < i → l.entries[j]? = some e → e.2 = 1 → e.1.base = 0 →
    e.1.size ≤ s.conventional
  low : ∀ {j e}, j < i → l.entries[j]? = some e → Covers e lowRam → s.low = true
  high : ∀ {j e}, j < i → l.entries[j]? = some e → Covers e highRam → s.high = true

structure Scan.Accept (l : Loader) (s : Scan) : Prop where
  low : s.low = true
  high : s.high = true
  info : l.info.toNat < 0x100000 → l.info.toNat + 52 ≤ s.conventional
  map : l.map.toNat ≤ 0xfffff → l.map.toNat + 24*l.entries.length ≤ s.conventional
  mods : l.mods.toNat ≤ 0xfffff → l.mods.toNat + 16*l.sources.length ≤ s.conventional
  cmd : l.cmd.toNat ≤ 0xfffff → l.cmd.toNat + 256 ≤ s.conventional

namespace Scan

variable {s : Scan}

theorem first (l : Loader) : Seen l 0 start :=
  ⟨by decide,by decide,fun _ _ => Nat.zero_le _,
    fun hj => False.elim (Nat.not_lt_zero _ hj),
    fun hj => False.elim (Nat.not_lt_zero _ hj),
    fun hj => False.elim (Nat.not_lt_zero _ hj)⟩

theorem keep_low (h : s.low = true) (e : Entry) : (s.advance e).low = true := by
  by_cases use : e.2 = 1 <;> simp [advance,use,h]

theorem keep_high (h : s.high = true) (e : Entry) : (s.advance e).high = true := by
  by_cases use : e.2 = 1 <;> simp [advance,use,h]

theorem set_low (s : Scan) (h : Covers e lowRam) : (s.advance e).low = true := by
  obtain ⟨kind,lo,hi⟩ := h
  change e.1.base.toNat ≤ 0x100000 at lo
  change 0x40000000 ≤ e.1.base.toNat + e.1.size at hi
  simp [advance,kind,show ¬ 0x100001 ≤ e.1.base.toNat by omega,hi]

theorem set_high (s : Scan) (h : Covers e highRam) : (s.advance e).high = true := by
  obtain ⟨kind,lo,hi⟩ := h
  change e.1.base.toNat ≤ 0x100000000 at lo
  change 0x4000000000 ≤ e.1.base.toNat + e.1.size at hi
  simp [advance,kind,show ¬ 0x100000001 ≤ e.1.base.toNat by omega,
    show 0x3fffffffff < e.1.base.toNat + e.1.size by omega]

theorem Seen.step (prev : Seen l i s) (h : l.Valid w env m) (atIndex : l.entries[i]? = some e) :
    Seen l (i+1) (s.advance e) := by
  have bound := (h.memoryMap.2.1 i e atIndex).2.2.2.2.2.1
  have last : (s.advance e).last = e.1.base.toNat + e.1.size := by
    unfold advance
    dsimp only
    split <;> rfl
  refine ⟨last.symm ▸ bound,?_,?_,?_,?_,?_⟩
  · have := prev.convBound
    unfold advance
    dsimp only
    split
    · change (if e.1.base = 0 then e.1.size else s.conventional) < 2^64
      split <;> omega
    · exact prev.convBound
  · intro j f lt hj
    rw [last]
    exact ordered h atIndex hj lt
  · intro j f lt hj kind zero
    by_cases eq : j = i
    · subst j
      have eq := Option.some.inj (hj.symm.trans atIndex)
      subst f
      simp [advance,kind,zero]
    · have pos := (h.memoryMap.2.1 j f hj).2.2.2.2.1
      have before := ordered h hj atIndex (by omega)
      have nz : e.1.base ≠ 0 := by
        intro hz
        rw [hz] at before
        change f.1.base.toNat + f.1.size ≤ 0 at before
        omega
      have old := prev.zero (by omega) hj kind zero
      by_cases use : e.2 = 1
      · simpa only [advance,ite_eq_left use,ite_eq_right nz] using old
      · simpa [advance,use] using old
  · intro j f lt hj cov
    by_cases eq : j = i
    · subst j
      have eq := Option.some.inj (hj.symm.trans atIndex)
      subst f
      exact set_low s cov
    exact keep_low (prev.low (by omega) hj cov) e
  · intro j f lt hj cov
    by_cases eq : j = i
    · subst j
      have eq := Option.some.inj (hj.symm.trans atIndex)
      subst f
      exact set_high s cov
    exact keep_high (prev.high (by omega) hj cov) e

theorem Seen.conventional (prev : Seen l l.entries.length s) (cov : Conventional l r)
    (lo : r.base.toNat < 0x100000) : r.base.toNat + r.size ≤ s.conventional := by
  obtain ⟨e,mem,k,b,size⟩ := cov lo
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  exact Nat.le_trans size (prev.zero hi (List.getElem?_eq_getElem hi) k b)

theorem Seen.accept (prev : Seen l l.entries.length s) (h : l.Valid w env m) :
    Accept l s := by
  constructor
  · obtain ⟨e,mem,cov⟩ := low_covered h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    exact prev.low hi (List.getElem?_eq_getElem hi) cov
  · obtain ⟨e,mem,cov⟩ := high_covered h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    exact prev.high hi (List.getElem?_eq_getElem hi) cov
  · exact prev.conventional (conventional_info h)
  · exact fun lo => prev.conventional (conventional_map h) (Nat.lt_succ_of_le lo)
  · exact fun lo => prev.conventional (conventional_mods h) (Nat.lt_succ_of_le lo)
  · exact fun lo => prev.conventional (conventional_cmd h) (Nat.lt_succ_of_le lo)

def atCut (l : Loader) : Nat → Scan
  | 0 => start
  | i+1 => if hi : i < l.entries.length then (atCut l i).advance l.entries[i] else atCut l i

theorem atCut_step (atIndex : l.entries[i]? = some e) :
    atCut l (i+1) = (atCut l i).advance e := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
  rw [atCut,dite_eq_left hi]

theorem seen (h : l.Valid w env m) (hi : i ≤ l.entries.length) : Seen l i (atCut l i) := by
  induction i with
  | zero => exact first _
  | succ i ih =>
    have pos : i < l.entries.length := hi
    have atIndex := List.getElem?_eq_getElem pos
    rw [atCut_step atIndex]
    exact (ih (Nat.le_of_lt pos)).step h atIndex

end Scan

end Kernel.Proofs.Direct.PrepMap
