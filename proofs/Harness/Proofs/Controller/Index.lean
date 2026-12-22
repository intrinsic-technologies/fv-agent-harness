import Harness.Proofs.Controller.Placed

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}

def word (n : Nat) := BitVec.ofNat 64 n
def word32 (n : Nat) := BitVec.ofNat 32 n

section
omit [Bindings] translation events [MemoryModel σ]

theorem natWord (h : i < 2^64) : (word i).toNat = i := Nat.mod_eq_of_lt h
theorem natWord32 (h : i < 2^32) : (word32 i).toNat = i := Nat.mod_eq_of_lt h

theorem widen32 (h : i < 2^32) : (word32 i).setWidth 64 = word i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,natWord32 h,natWord (by omega)]
  omega

theorem shrink32 (h : i < 2^32) : (word i).setWidth 32 = word32 i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,natWord (by omega),natWord32 h]
  omega

theorem successor (i : Nat) : word i + 1 = word (i+1) := by
  rw [word,word,BitVec.ofNat_add]
  rfl

theorem distinct (a : i < 2^64) (b : j < 2^64) (ne : i ≠ j) : word i ≠ word j := by
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [natWord a,natWord b] at same
  exact ne same

theorem plus_zero (x : Word) : x + 0 = x := by simp

theorem destination (h : pos+i < 2^32) :
    ((word pos + (word i <<< 0) + 0).setWidth 32).setWidth 64 +
      (requestAddr <<< 0) + 0 = bump (bump requestAddr pos) i := by
  rw [BitVec.shiftLeft_zero,plus_zero,BitVec.shiftLeft_zero,plus_zero,
    ← bump_add,show word pos + word i = word (pos+i) from (BitVec.ofNat_add ..).symm,
    shrink32 h,widen32 h,BitVec.add_comm]
  rfl

def appendPc (n i : Nat) := if i < n then 0x490 else 0x4a5

theorem choose_next (lt : i < n) (small : n < 2^64) :
    (if !(word n == word i + 1) then 0x490 else 0x4a5) = appendPc n (i+1) := by
  rw [successor,appendPc]
  by_cases last : n = i+1
  · rw [last]
    simp
  · have ne := distinct small (by omega) last
    simp [ne,show i+1 < n by omega]

theorem octet_wide (v : BitVec 8) : (v.setWidth 64).setWidth 8 = v :=
  (show ∀ b : BitVec 8, (b.setWidth 64).setWidth 8 = b by decide) v

end

end JobChannel.Controller
