import Harness.Proofs.ProcessToolsPrologue

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {m m' : Mem} {pos v : Word} {xs : List Word} {P : Nat → Prop}

def StackWords (m : Mem) (pos : Word) : List Word → Prop
  | [] => True
  | x :: rest => pos.toNat + 8 < 2^64 ∧ memLoad m pos 64 = x ∧ StackWords m (pos+8) rest

theorem StackWords.head (h : StackWords m pos (v::xs)) : memLoad m pos 64 = v := h.2.1

theorem StackWords.tail (h : StackWords m pos (v::xs)) : StackWords m (pos+8) xs := h.2.2

theorem StackWords.keep (h : StackWords m pos xs) (d : Changed m m' P)
    (low : ∀ j, P j → j < pos.toNat) : StackWords m' pos xs := by
  induction xs generalizing pos with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [StackWords] at h
    obtain ⟨room,load,tail⟩ := h
    refine ⟨room,?_,ih tail ?_⟩
    · rw [d.load pos 64 (by omega) (by intro j l _ bad; exact (Nat.not_lt_of_le l) (low j bad)),load]
    · intro j hj
      rw [BitVec.toNat_add_of_lt room]
      change j < pos.toNat + 8
      have := low j hj
      omega

theorem StackWords.push (h : StackWords m pos xs)
    (value : memLoad m' (pos-8) 64 = v) (d : Changed m m' (SpanAt (pos-8) 8))
    (low : 8 ≤ pos.toNat := by decide) : StackWords m' (pos-8) (v::xs) := by
  have loc : (pos-8).toNat = pos.toNat-8 := sub_nat low
  refine ⟨by have := pos.isLt; omega,value,?_⟩
  rw [BitVec.sub_add_cancel]
  exact h.keep d (by unfold SpanAt; intros; omega)

theorem StackWords.single (h : memLoad m pos 64 = v)
    (room : pos.toNat + 8 < 2^64 := by decide) : StackWords m pos [v] :=
  ⟨room,h,True.intro⟩

end JobChannel.HTTPS.Agent.ProcessTools
