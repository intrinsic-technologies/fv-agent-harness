import Harness.Proofs.Broker.WriteFrame
import X86Proofs.Core.Shift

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

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n : Nat}
  {origin last : X86.State σ} {fd : Word32} {raw body : Bytes}
  {rs : List Harness.Outcome} {log : List Offer} {ra : Word}

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]
variable {z : Word32} {x : Word}

def headerPart (z : Word32) (i : Nat) : Bytes := 0x11 :: (le32 z.toNat).take i

def ofLength (z : Word32) (i : Nat) := (z.toNat / 2^(i*8)).toUInt8

def shiftWord (i : Nat) := BitVec.ofNat 64 (i*8)

theorem header_count (z : Word32) (ok : i ≤ 4) : (headerPart z i).length = i+1 := by
  simp [headerPart,List.length_take,le32,Nat.min_eq_left ok]

theorem header_next (z : Word32) (ok : i < 4) :
    headerPart z i ++ [ofLength z i] = headerPart z (i+1) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · unfold ofLength
    rw [show 2^(0*8) = (1 : Nat) by rfl,Nat.div_one]
    rfl
  · rfl
  · rfl
  · rfl

theorem header_whole (len : raw.length = z.toNat) :
    headerPart z 4 = (Harness.Frame.reply raw).header := by
  change headerPart z 4 = 0x11 :: le32 raw.length
  rw [len]
  rfl

theorem shift_count (ok : i < 4) :
    shiftCount 32 ((shiftWord i).setWidth 8) = i*8 := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> decide

theorem length_byte (z : Word32) (i : Nat) :
    UInt8.ofBitVec (((z >>> (i*8)).setWidth 64).setWidth 8) = ofLength z i := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  change (((z >>> (i*8)).setWidth 64).setWidth 8).toNat = (z.toNat / 2^(i*8)) % 256
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

theorem next_shift (i : Nat) : shiftWord i + 8 = shiftWord (i+1) := by
  rw [shiftWord,shiftWord,Nat.succ_mul,BitVec.ofNat_add]
  rfl

theorem back_edge (ok : i < 4) : (!(shiftWord (i+1) == 32)) = decide (i+1 < 4) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> decide

theorem one_byte {m : σ} {v : UInt8} (h : PhysicalMemory.read m x = some v) :
    Resident m x [v] := by
  intro j hj
  have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  rw [bump_zero]; exact h

end

end Binary

end JobChannel.Broker.Linked
