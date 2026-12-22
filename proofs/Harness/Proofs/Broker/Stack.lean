import Harness.Proofs.Broker.Change

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

def floor : Nat := 0x100300000

variable [DataModel σ] {lo hi : Nat} {p v : Word} {n : Nat} {vs : List Word}

def Lower (s : X86.State σ) : Word → Nat → Prop
  | x, 0 => floor ≤ x.toNat
  | x, n+1 => floor+8 ≤ x.toNat ∧ DataWritable s (x-8) 8 ∧
      DataReadable s (x-8) 8 ∧ Lower s (x-8) n

def Upper (s : X86.State σ) : Word → List Word → Prop
  | _, [] => True
  | a, w :: ws => DataReadable s a 8 ∧ memLoad s.external a 64 = w ∧ Upper s (a+8) ws

structure Bank (s : X86.State σ) (n : Nat) (vs : List Word) : Prop where
  free : Lower s (stackPtr s) n
  used : Upper s (stackPtr s) vs

theorem Lower.low (h : Lower s p n) : floor ≤ p.toNat := by
  cases n with
  | zero => exact h
  | succ n => exact Nat.le_trans (Nat.le_add_right _ _) h.1

theorem Lower.move (h : Lower s p n) (ch : Change s t lo hi) : Lower t p n := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    exact ⟨h.1,ch.write h.2.1,ch.read h.2.2.1,ih h.2.2.2⟩

theorem Lower.fewer {k : Nat} (h : Lower s p n) (le : k ≤ n) : Lower s p k := by
  induction k generalizing n p with
  | zero => exact h.low
  | succ k ih =>
    cases n with
    | zero => contradiction
    | succ n => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2 (by omega)⟩

theorem Upper.move (h : Upper s p vs) (ch : Change s t lo hi) (off : hi ≤ p.toNat) :
    Upper t p vs := by
  induction vs generalizing p with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨ch.read h.1,(ch.above off h.1).trans h.2.1,ih h.2.2 ?_⟩
    have big : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
    have low := h.1.low
    rw [BitVec.toNat_add_of_lt] <;>
      simp only [show (8 : Word).toNat = 8 by rfl] <;> omega

theorem Bank.next (b : Bank s n vs) (sp : stackPtr t = stackPtr s)
    (ch : Change s t lo hi) (off : hi ≤ (stackPtr s).toNat) : Bank t n vs :=
  ⟨by rw [sp]; exact b.free.move ch,by rw [sp]; exact b.used.move ch off⟩

theorem Bank.same (b : Bank s n vs) (sp : stackPtr t = stackPtr s)
    (mem : t.external = s.external) : Bank t n vs :=
  b.next sp (.still (lo := 0) mem) (Nat.zero_le _)

theorem Bank.room (b : Bank s (n+1) vs) : DataWritable s (pushAddr s) 8 := b.free.2.1

theorem Bank.top (b : Bank s n (v::vs)) : stackTop s = v := b.used.2.1

theorem Bank.pop (b : Bank s n (v::vs)) (rsp : stackPtr t = stackPtr s + 8)
    (ch : Change s t lo hi) (off : hi ≤ (stackPtr s + 8).toNat) : Bank t 0 vs := by
  have large := b.free.low
  have small := b.used.1.low
  have big : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
  constructor
  · rw [rsp,Lower,BitVec.toNat_add_of_lt] <;>
      simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  · rw [rsp]; exact b.used.2.2.move ch off

end Binary

end JobChannel.Broker.Linked
