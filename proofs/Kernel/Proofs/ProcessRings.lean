import Kernel.Spec.Guarantees.ProcessView.Rings
import Kernel.Proofs.Memory

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ProcessRings
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

variable {s : TraceStates} {k n d : Nat} {p q : Rings.Pipe}

def head (s : TraceStates) (t : Nat) (p : Rings.Pipe) : Nat :=
  (ramReadU32 (s t).cpu.external (Rings.base p + 12)).toNat

def Lag (s : TraceStates) (k : Nat) (p : Rings.Pipe) (n d : Nat) : Prop :=
  Rings.live s k p n → head s (k+n) p = (Rings.front s k p n + d) % Rings.capacity

theorem front_lt (s : TraceStates) (k : Nat) (p : Rings.Pipe) :
    ∀ n, Rings.front s k p n < Rings.capacity
  | 0 => show 0 < 4096 by decide
  | _+1 => Nat.mod_lt _ (by decide)

theorem front_succ : Rings.front s k p (n+1) =
    (Rings.front s k p n + (Rings.count s (k+n) p - Rings.count s (k+(n+1)) p)) %
      Rings.capacity := rfl

theorem live_mono : ∀ {m}, m ≤ n → Rings.live s k p n → Rings.live s k p m := by
  induction n with
  | zero => intro m hm h; rw [Nat.le_zero.mp hm]; exact h
  | succ n ih =>
    intro m hm h
    rcases Nat.lt_or_eq_of_le hm with lt | rfl
    · exact ih (Nat.le_of_lt_succ lt) h.1
    · exact h

theorem Lag.start (h : head s k p = 0) : Lag s k p 0 0 := by
  intro _
  show head s k p = (0 + 0) % Rings.capacity
  rw [h]
  rfl

theorem Lag.eq (h : Lag s k p n 0) (live : Rings.live s k p n) :
    head s (k+n) p = Rings.front s k p n := by
  rw [h live, Nat.add_zero, Nat.mod_eq_of_lt (front_lt s k p n)]

theorem Lag.lt (h : Lag s k p n d) (live : Rings.live s k p n) :
    head s (k+n) p < Rings.capacity := by
  rw [h live]
  exact Nat.mod_lt _ (by decide)

theorem Lag.step {d e : Nat} (h : Lag s k p n d)
    (moved : Rings.live s k p (n+1) →
      head s (k+(n+1)) p = (head s (k+n) p + e) % Rings.capacity)
    (le : Rings.count s (k+n) p - Rings.count s (k+(n+1)) p ≤ d + e) :
    Lag s k p (n+1) (d + e - (Rings.count s (k+n) p - Rings.count s (k+(n+1)) p)) := by
  intro live
  rw [moved live, h live.1, front_succ, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

theorem Lag.keep {d : Nat} (h : Lag s k p n d)
    (same : Rings.live s k p (n+1) → head s (k+(n+1)) p = head s (k+n) p)
    (le : Rings.count s (k+n) p - Rings.count s (k+(n+1)) p ≤ d) :
    Lag s k p (n+1) (d - (Rings.count s (k+n) p - Rings.count s (k+(n+1)) p)) := by
  have step := h.step (e := 0) (fun live => by
    rw [same live, Nat.add_zero, Nat.mod_eq_of_lt (h.lt live.1)]) (by omega)
  rwa [Nat.add_zero] at step

theorem Lag.quiet {d : Nat} (h : Lag s k p n d)
    (same : Rings.live s k p (n+1) → head s (k+(n+1)) p = head s (k+n) p)
    (count : Rings.count s (k+(n+1)) p = Rings.count s (k+n) p) :
    Lag s k p (n+1) d := by
  have step := h.keep same (by omega)
  rwa [count, Nat.sub_self, Nat.sub_zero] at step

theorem Lag.grow {d : Nat} (h : Lag s k p n d)
    (same : Rings.live s k p (n+1) → head s (k+(n+1)) p = head s (k+n) p)
    (le : Rings.count s (k+n) p ≤ Rings.count s (k+(n+1)) p) :
    Lag s k p (n+1) d := by
  have step := h.keep same (by omega)
  rwa [Nat.sub_eq_zero_of_le le, Nat.sub_zero] at step

def slot (s : TraceStates) (k : Nat) (p : Rings.Pipe) (n j : Nat) : Nat :=
  (Rings.front s k p n + j) % Rings.capacity

theorem append_apart {f c i j : Nat} (hj : j < c) (hi : c + i < Rings.capacity) :
    ((f + c) % Rings.capacity + i) % Rings.capacity ≠ (f + j) % Rings.capacity := by
  have hi' : c + i < 4096 := hi
  show ((f + c) % 4096 + i) % 4096 ≠ (f + j) % 4096
  omega

theorem Journal.succ (j : Rings.Journal s k n) (step : Rings.Step s k n) :
    Rings.Journal s k (n+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact j i lt
  · exact step

theorem readByte_frame {P : Kernel.Proofs.Direct.Addr → Prop} {m m' : Ram}
    {a : Kernel.Proofs.Direct.Addr} (fr : Kernel.Proofs.Direct.Frame P m m') (h : P a) :
    ramReadByte m' a = ramReadByte m a := by
  unfold ramReadByte
  rw [show PhysicalMemory.read m' a = PhysicalMemory.read m a from fr a h]

theorem readU32_frame {P : Kernel.Proofs.Direct.Addr → Prop} {m m' : Ram}
    {a : Kernel.Proofs.Direct.Addr} (fr : Kernel.Proofs.Direct.Frame P m m')
    (h0 : P a) (h1 : P (a + 1)) (h2 : P (a + 2)) (h3 : P (a + 3)) :
    ramReadU32 m' a = ramReadU32 m a := by
  unfold ramReadU32
  rw [readByte_frame fr h0, readByte_frame fr h1, readByte_frame fr h2, readByte_frame fr h3]

end Kernel.Proofs.Direct.ProcessRings
