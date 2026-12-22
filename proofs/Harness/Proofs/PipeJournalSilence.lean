import Harness.Proofs.FifoEffects

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}

structure Silent (r : KernelRun) (k n : Nat) (d : Pipe) : Prop where
  keep : Preserves (record r k n d) (slot r k n d) (slot r k (n+1) d)
  record_eq : record r k (n+1) d = record r k n d
  write_eq : written r k n d = []
  read_eq : read r k n d = []

abbrev Idle (r : KernelRun) (k n : Nat) := ∀ d, Silent r k n d

theorem Frames.advance (h : Frames r k n)
    (keep : ∀ d, Preserves (record r k n d) (slot r k n d) (slot r k (n+1) d)) :
    Frames r k (n+1) := by
  refine ⟨h.start,?_⟩
  intro t ht
  by_cases e : t = n
  · subst t; exact keep
  exact h.keep t (by omega)

theorem Idle.advance (h : Idle r k n) (ok : Frames r k n) : Frames r k (n+1) :=
  ok.advance fun d => (h d).keep

theorem Silent.of_same (ok : Frames r k n)
    (live : (sampleAt r (k+n+1) d).allocated = (sampleAt r (k+n) d).allocated)
    (used : (sampleAt r (k+n+1) d).buffer.used = (sampleAt r (k+n) d).buffer.used)
    (cells : (record r k n d).lost = none →
      Keeps (record r k n d) (slot r k n d) (slot r k (n+1) d)) :
    Silent r k n d := by
  change (slot r k (n+1) d).allocated = (slot r k n d).allocated at live
  change (slot r k (n+1) d).buffer.used = (slot r k n d).buffer.used at used
  constructor
  · exact ⟨fun active _ => Nat.le_trans (Nat.le_of_eq used) ((ok.valid d).1 active).2,fun active _ => cells active⟩
  · rw [record]
    by_cases active : (record r k n d).lost = none
    · exact steady active (live.trans ((ok.valid d).1 active).1) used.symm
    exact frozen active
  · unfold written increase
    rw [pushed_nil _ (Nat.le_of_eq used),ite_self]
  · unfold read decrease
    rw [popped_nil _ (Nat.le_of_eq used.symm),ite_self]

theorem Stationary.silent (h : Stationary r (k+n) d) (ok : Frames r k n) :
    Silent r k n d :=
  .of_same ok h.live h.used (fun _ l _ => h.cells _ (((record r k n d).view (slot r k n d)).in_range l))

theorem Idle.of_all (ok : Frames r k n) (still : ∀ d, Stationary r (k+n) d) :
    Idle r k n := fun d => (still d).silent ok

theorem Idle.user {l : Fin 16} (ok : Frames r k n) (proof : Device.Confined)
    (u : Device.User r (k+n) l) : Idle r k n :=
  Idle.of_all ok (userStays proof u).all

theorem index_injective {buf : Ring} {i l : Nat} (ok : buf.Bounded)
    (hi : i < chunkMax) (hl : l < chunkMax) (eq : buf.index i = buf.index l) :
    i = l := by
  have e := congrArg buf.offset eq
  rw [buf.locate ok hi,buf.locate ok hl] at e
  exact e

theorem Put.free {b : UInt8} {off : Nat} (h : Put r (k+n) d i b) (ok : Frames r k n)
    (pos : i = ((record r k n d).view (slot r k n d)).index off)
    (room : (slot r k n d).buffer.used ≤ off) (fits : off < chunkMax) :
    Idle r k n := by
  intro e
  by_cases diff : d = e
  · subst e
    apply Silent.of_same ok h.live h.used
    intro live l hl
    let buf := (record r k n d).view (slot r k n d)
    have bound : buf.Bounded := ⟨Nat.mod_lt _ (by decide),((ok.valid d).1 live).2⟩
    apply h.cells _ (buf.in_range l)
    intro eq
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hl room)
      (index_injective bound (Nat.lt_of_lt_of_le hl bound.2) fits (eq.trans pos))
  exact (h.other e diff).silent ok

end JobChannel.HTTPS.Agent.Pipes
