import Harness.Proofs.HugeIteration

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

variable {lim : Word}

structure HugeSwept (r : KernelRun) (k l : Nat) (s : Fin 16) (i n : Nat) : Prop where
  trail : Trail r k l (hugeTouched s i n)
  pages : mappedCount r l s = hugeDropCount (M r k) s i n (mappedCount r k s)
  entries : ∀ j, i ≤ j → j < i+n → D r l (hugePde s j) 64 =
    if hugeAbsent (M r k) s j then D r k (hugePde s j) 64 else 0
  rd : hugeBackedRange s i n (M r l)

theorem HugeSwept.prepend {m : Nat} (a : HugeRemoval r k m slot i)
    (more : HugeSwept r m l slot (i+1) n) (bd : i+n+1 ≤ 16384)
    (rd : hugeBackedRange slot i (n+1) (M r k)) :
    HugeSwept r k l slot i (n+1) := by
  have same (j : Nat) (lo : i+1 ≤ j) (hi : j < i+1+n) :
      hugeAbsent (M r m) slot j ↔ hugeAbsent (M r k) slot j :=
    (moveHugePde a.trail (by omega) (rd j (by omega) (by omega))
      (hugePdeApart slot (by omega) (by omega) (by omega))).2
  refine ⟨(a.trail.widen ?_).trans (more.trail.widen ?_),?_,?_,?_⟩
  · rintro y (hit|hit)
    · exact .inr ⟨i,by omega,by omega,hit⟩
    · exact .inl hit
  · rintro y (hit|⟨j,lo,hi,hit⟩)
    · exact .inl hit
    · exact .inr ⟨j,by omega,by omega,hit⟩
  · rw [more.pages,sameHugeCount same,a.pages]
    rfl
  · intro j lo hi
    by_cases eq : i = j
    · subst j
      refine (sameHugeWord more.trail (i := i) (by omega) slot ?_).trans a.entry
      rintro y hit (count|⟨j,lo,hi,conflict⟩)
      · have b := hugePdeBounds slot (i := i) (by omega)
        have c := fieldNat slot (j := 760) (by decide)
        unfold area at *
        omega
      · exact hugePdeApart slot (i := j) (by omega) (by omega) (by omega) y hit (.inl conflict)
    · have eq' := same j (by omega) (by omega)
      rw [more.entries j (by omega) (by omega),sameHugeWord a.trail (i := j) (by omega) slot
        (hugePdeApart slot (by omega) (by omega) eq)]
      by_cases miss : hugeAbsent (M r m) slot j
      · rw [ite_eq_left miss,ite_eq_left (eq'.mp miss)]
      · rw [ite_eq_right miss,ite_eq_right (fun t => miss (eq'.mpr t))]

  · intro j lo hi
    by_cases eq : i = j
    · subst j
      refine (moveHugePde more.trail (by omega) a.rd ?_).1
      rintro y hit (count|⟨j,lo,hi,conflict⟩)
      · have b := hugePdeBounds slot (i := i) (by omega)
        have c := fieldNat slot (j := 760) (by decide)
        unfold area at *
        omega
      · exact hugePdeApart slot (i := j) (by omega) (by omega) (by omega) y hit (.inl conflict)
    · exact more.rd j (by omega) (by omega)

theorem hugeUnmapSweep {anchor : Nat} (o : Ordinary r) (base : IsRoot root)
    (h : Here r k root 0x207b4b) (paths : kernelPaths slot (M r k))
    (u : HugeURegs r k slot sp lim i anchor)
    (bd : i+n+1 ≤ 16384) (rd : hugeBackedRange slot i (n+1) (M r k))
    (last : (hugeVaAt (i+n)).toNat < lim.toNat) (stop : lim.toNat ≤ (hugeVaAt (i+n+1)).toNat) :
    ∃ l, Here r l root 0x207b76 ∧ HugeURegs r l slot sp lim (i+n+1) anchor ∧
      kernelPaths slot (M r l) ∧ HugeSwept r k l slot i (n+1) := by
  induction n generalizing i k with
  | zero =>
    have lt : i < 16384 := by omega
    obtain ⟨l,atAdd,u',tab,rem⟩ := hugeUnmapOne o h base paths u lt (rd i (by omega) (by omega))
    obtain ⟨step,regs⟩ := hugeUnmapAdvance o atAdd u'
    rw [ite_eq_right (Nat.not_lt_of_ge stop)] at step
    have s : HugeSwept r l (l+3) slot (i+1) 0 := by
      refine ⟨step.trail.widen (fun _ z => False.elim z),countRead step.trail slot,?_,?_⟩ <;> intro j lo hi <;> omega
    exact ⟨_,step.atEnd,regs,kernelPathsOfTrail tab step.trail (fun _ z => False.elim z),
      s.prepend rem bd rd⟩
  | succ n ih =>
    have lt : i < 16384 := by omega
    obtain ⟨l,atAdd,u',tab,rem⟩ := hugeUnmapOne o h base paths u lt (rd i (by omega) (by omega))
    obtain ⟨step,regs⟩ := hugeUnmapAdvance o atAdd u'
    have cont : (hugeVaAt (i+1)).toNat < lim.toNat := by
      rw [hugeVaNat (i := i+n.succ) (by omega)] at last
      rw [hugeVaNat (i := i+1) (by omega)]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.add_le_add_left (Nat.succ_pos n) i)) _) last
    rw [ite_eq_left cont] at step
    have prefixTr := rem.trail.after step.trail
    have rd' : hugeBackedRange slot (i+1) (n+1) (M r (l+3)) := by
      intro j lo hi
      exact (moveHugePde prefixTr (by omega) (rd j (by omega) (by omega))
        (hugePdeApart slot lt (by omega) (by omega))).1
    have tab' := kernelPathsOfTrail tab step.trail (fun _ z => False.elim z)
    rw [show i + Nat.succ n = i + 1 + n by omega] at last stop
    obtain ⟨endIdx,endPc,endRegs,finalTab,s⟩ := ih step.atEnd tab' regs (by omega) rd' last stop
    have rem' : HugeRemoval r k (l+3) slot i :=
      ⟨prefixTr,(countRead step.trail slot).trans rem.pages,
        (sameHugeWord step.trail lt slot (fun _ _ z => z)).trans rem.entry,
        (fun z => (rem.skip z).trans step.trail),(moveHugePde step.trail lt rem.rd (fun _ _ z => z)).1⟩
    rw [show i + 1 + n + 1 = i + n.succ + 1 by omega] at endRegs
    exact ⟨endIdx,endPc,endRegs,finalTab,s.prepend rem' bd rd⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
