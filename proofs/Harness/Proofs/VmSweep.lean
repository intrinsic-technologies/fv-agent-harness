import Harness.Proofs.VmIteration
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

variable {lim : Word} {j : Nat}
def touched (s : Fin 16) (i n y : Nat) :=
  area (field s 760) 8 y ∨ ∃ j, i ≤ j ∧ j < i+n ∧ area (pteAt s j) 8 y

def backedRange (s : Fin 16) (i n : Nat) (mem : Ram) :=
  ∀ j, i ≤ j → j < i+n → Backed mem (pteAt s j) 8

def dropCount (mem : Ram) (s : Fin 16) (i : Nat) : Nat → Word → Word
  | 0, c => c
  | n+1, c => dropCount mem s (i+1) n (if absent mem s i then c else c - 1)

theorem sameCount {m m' : Ram}
    (eq : ∀ j, i ≤ j → j < i+n → (absent m slot j ↔ absent m' slot j)) :
    dropCount m slot i n w = dropCount m' slot i n w := by
  induction n generalizing i w with
  | zero => rfl
  | succ n ih =>
    have start := eq i (by omega) (by omega)
    rw [dropCount,dropCount]
    by_cases ok : absent m slot i
    · rw [ite_eq_left ok,ite_eq_left (start.mp ok)]
      exact ih (fun j lo hi => eq j (by omega) (by omega))
    · rw [ite_eq_right ok,ite_eq_right (fun h => ok (start.mpr h))]
      exact ih (fun j lo hi => eq j (by omega) (by omega))

theorem pteApart (s : Fin 16) (hi : i < 16384) (hj : j < 16384) (ne : i ≠ j) :
    ∀ y, area (pteAt s j) 8 y → ¬ pairMask s (pteAt s i) y := by
  have b := pteNat s hi
  have c := pteNat s hj
  have d := fieldNat s (j := 760) (by decide)
  unfold area pairMask area
  omega

theorem touchedBounds (s : Fin 16) (ok : i+n ≤ 16384) {y : Nat} (hit : touched s i n y) :
    area (field s 760) 8 y ∨ 0x1a00000 ≤ y ∧ y < 0x21a00000 ∧ area (Transfer.ptBase s) (16384*8) y := by
  rcases hit with h|⟨j,lo,hi,h⟩
  · exact .inl h
  have := pteNat s (i := j) (by omega)
  unfold area at *
  right
  omega

structure Swept (r : KernelRun) (k l : Nat) (s : Fin 16) (i n : Nat) : Prop where
  trail : Trail r k l (touched s i n)
  pages : mappedCount r l s = dropCount (M r k) s i n (mappedCount r k s)
  entries : ∀ j, i ≤ j → j < i+n → D r l (pteAt s j) 64 =
    if absent (M r k) s j then D r k (pteAt s j) 64 else 0
  rd : backedRange s i n (M r l)

theorem Swept.prepend {m : Nat} (a : Removal r k m slot i)
    (more : Swept r m l slot (i+1) n) (bd : i+n+1 ≤ 16384)
    (rd : backedRange slot i (n+1) (M r k)) :
    Swept r k l slot i (n+1) := by
  have same (j : Nat) (lo : i+1 ≤ j) (hi : j < i+1+n) :
      absent (M r m) slot j ↔ absent (M r k) slot j :=
    (movePte a.trail (by omega) (rd j (by omega) (by omega))
      (pteApart slot (by omega) (by omega) (by omega))).2
  refine ⟨(a.trail.widen ?_).trans (more.trail.widen ?_),?_,?_,?_⟩
  · rintro y (hit|hit)
    · exact .inr ⟨i,by omega,by omega,hit⟩
    · exact .inl hit
  · rintro y (hit|⟨j,lo,hi,hit⟩)
    · exact .inl hit
    · exact .inr ⟨j,by omega,by omega,hit⟩
  · rw [more.pages,sameCount same,a.pages]
    rfl
  · intro j lo hi
    by_cases eq : i = j
    · subst j
      refine (sameHighWord more.trail (i := i) (by omega) slot ?_).trans a.entry
      rintro y hit (count|⟨j,lo,hi,conflict⟩)
      · have b := pteNat slot (i := i) (by omega)
        have c := fieldNat slot (j := 760) (by decide)
        unfold area at *
        omega
      · exact pteApart slot (i := j) (by omega) (by omega) (by omega) y hit (.inl conflict)
    · have eq' := same j (by omega) (by omega)
      rw [more.entries j (by omega) (by omega),sameHighWord a.trail (i := j) (by omega) slot
        (pteApart slot (by omega) (by omega) eq)]
      by_cases miss : absent (M r m) slot j
      · rw [ite_eq_left miss,ite_eq_left (eq'.mp miss)]
      · rw [ite_eq_right miss,ite_eq_right (fun t => miss (eq'.mpr t))]

  · intro j lo hi
    by_cases eq : i = j
    · subst j
      refine (movePte more.trail (by omega) a.rd ?_).1
      rintro y hit (count|⟨j,lo,hi,conflict⟩)
      · have b := pteNat slot (i := i) (by omega)
        have c := fieldNat slot (j := 760) (by decide)
        unfold area at *
        omega
      · exact pteApart slot (i := j) (by omega) (by omega) (by omega) y hit (.inl conflict)
    · exact more.rd j (by omega) (by omega)

theorem unmapSweep {anchor : Nat} (o : Ordinary r) (base : IsRoot root)
    (h : Here r k root 0x20559b) (paths : kernelPaths slot (M r k))
    (u : URegs r k slot sp lim i anchor) (row : Transfer.Row slot (M r k))
    (bd : i+n+1 ≤ 16384) (rd : backedRange slot i (n+1) (M r k))
    (last : (vaAt (i+n)).toNat < lim.toNat) (stop : lim.toNat ≤ (vaAt (i+n+1)).toNat) :
    ∃ l, Here r l root 0x2055ef ∧ R r l 4 = sp ∧ R r l 7 = proc slot ∧
      (∀ j : BitVec 5, 12 ≤ j.toNat → R r l j = R r anchor j) ∧ kernelPaths slot (M r l) ∧ Swept r k l slot i (n+1) := by
  induction n generalizing i k with
  | zero =>
    have lt : i < 16384 := by omega
    obtain ⟨l,atAdd,u',tab,rem⟩ := unmapOne o h base paths u lt row (rd i (by omega) (by omega))
    obtain ⟨step,regs⟩ := unmapAdvance o atAdd u'
    rw [ite_eq_right (Nat.not_lt_of_ge stop)] at step
    have s : Swept r l (l+3) slot (i+1) 0 := by
      refine ⟨step.trail.widen (fun _ z => False.elim z),countRead step.trail slot,?_,?_⟩ <;> intro j lo hi <;> omega
    exact ⟨_,step.atEnd,regs.ptr,regs.di,regs.upper,kernelPathsOfTrail tab step.trail (fun _ z => False.elim z),
      s.prepend rem bd rd⟩
  | succ n ih =>
    have lt : i < 16384 := by omega
    obtain ⟨l,atAdd,u',tab,rem⟩ := unmapOne o h base paths u lt row (rd i (by omega) (by omega))
    obtain ⟨step,regs⟩ := unmapAdvance o atAdd u'
    have cont : (vaAt (i+1)).toNat < lim.toNat := by
      rw [vaNat (i+n.succ) (by omega)] at last
      rw [vaNat (i+1) (by omega)]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (show 1 ≤ n.succ from Nat.succ_pos n) i)) _) last
    rw [ite_eq_left cont] at step
    have prefixTr := rem.trail.after step.trail
    have row' : Transfer.Row slot (M r (l+3)) := by
      apply row.preserveLow
      intro x hx
      apply prefixTr.byte x (.inl (by omega))
      have pte := pteNat slot lt
      have proc := fieldNat slot (j := 760) (by decide)
      unfold pairMask area
      omega
    have rd' : backedRange slot (i+1) (n+1) (M r (l+3)) := by
      intro j lo hi
      exact (movePte prefixTr (by omega) (rd j (by omega) (by omega))
        (pteApart slot lt (by omega) (by omega))).1
    have tab' := kernelPathsOfTrail tab step.trail (fun _ z => False.elim z)
    rw [show i + Nat.succ n = i + 1 + n by omega] at last stop
    obtain ⟨endIdx,endPc,pos,arg,upper,finalTab,s⟩ := ih step.atEnd tab' regs row' (by omega) rd' last stop
    have rem' : Removal r k (l+3) slot i :=
      ⟨prefixTr,(countRead step.trail slot).trans rem.pages,
        (sameHighWord step.trail lt slot (fun _ _ z => z)).trans rem.entry,
        (fun z => (rem.skip z).trans step.trail),(movePte step.trail lt rem.rd (fun _ _ z => z)).1⟩
    exact ⟨endIdx,endPc,pos,arg,upper,finalTab,s.prepend rem' bd rd⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
