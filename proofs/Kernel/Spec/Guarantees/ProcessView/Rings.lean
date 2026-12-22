import Kernel.Spec.Guarantees.Transport

/-! Time is relative to first user entry. A transfer commits at the store to the count. The read
routine stores the physical head before it changes the count, so the next unread byte is found by
counting past removals. A freed slot may later hold a new pipe; its traffic is excluded here. -/
set_option autoImplicit false
namespace Kernel.Spec.Guarantees.ProcessView.Rings
open Kernel.Spec.Platform

abbrev Pipe := Fin 4
abbrev capacity : Nat := 4096

def base (p : Pipe) : BitVec 64 :=
  BitVec.ofNat 64 (KernelLinkMap.pinned.pipeTableBase + p.val * KernelLinkMap.pinned.pipeStride)

def allocated (s : TraceStates) (t : Nat) (p : Pipe) : Bool :=
  ramReadU32 (s t).cpu.external (base p) == 1

def count (s : TraceStates) (t : Nat) (p : Pipe) : Nat :=
  (ramReadU32 (s t).cpu.external (base p + 16)).toNat

def cell (s : TraceStates) (t : Nat) (p : Pipe) (i : Nat) : UInt8 :=
  ramReadByte (s t).cpu.external (base p + BitVec.ofNat 64 (24 + i))

def live (s : TraceStates) (k : Nat) (p : Pipe) : Nat → Prop
  | 0 => True
  | n + 1 => live s k p n ∧ allocated s (k + (n + 1)) p = true

/-- Logical head. Its value is used only while the original ring is live. -/
def front (s : TraceStates) (k : Nat) (p : Pipe) : Nat → Nat
  | 0 => 0
  | n + 1 => (front s k p n + (count s (k + n) p - count s (k + (n + 1)) p)) % capacity

def changed (s : TraceStates) (k n : Nat) (p : Pipe) : Prop :=
  live s k p (n + 1) ∧ count s (k + n) p ≠ count s (k + (n + 1)) p

structure Step (s : TraceStates) (k n : Nat) : Prop where
  bounded : ∀ p, live s k p (n + 1) → count s (k + (n + 1)) p ≤ capacity
  occupied : ∀ p, live s k p (n + 1) → ∀ j < count s (k + n) p,
    let i := (front s k p n + j) % capacity
    cell s (k + (n + 1)) p i = cell s (k + n) p i
  single : ∀ p q, changed s k n p → changed s k n q → p = q

def Transfer (s : TraceStates) (k n : Nat) (p : Pipe) (write : Bool) (data : List UInt8) : Prop :=
  let a := count s (k + n) p
  let b := count s (k + (n + 1)) p
  live s k p (n + 1) ∧ data ≠ [] ∧
    if write then
      data = List.ofFn fun i : Fin (b - a) =>
        cell s (k + (n + 1)) p ((front s k p n + (a + i.val)) % capacity)
    else
      data = List.ofFn fun i : Fin (a - b) =>
        cell s (k + n) p ((front s k p n + i.val) % capacity)

def Journal (s : TraceStates) (k n : Nat) : Prop :=
  ∀ j < n, Step s k j

end Kernel.Spec.Guarantees.ProcessView.Rings
