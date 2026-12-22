import Kernel.Proofs.ConsoleRunMacPage

namespace Kernel.Proofs.Direct.Console.Payload
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace Image

private theorem append (a b : ByteArray) :
    a ++ b = ByteArray.mk (a.data ++ b.data) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change (a ++ b).data.toList = (a.data ++ b.data).toList
  rw [ByteArray.toList_data_append,Array.toList_append]

theorem size_append (a b : ByteArray) : (a ++ b).size = a.size+b.size := by
  rw [append]
  change (a.data ++ b.data).size = a.data.size + b.data.size
  rw [Array.size_append]

theorem byte_append (a b : ByteArray) (i : Nat) :
    baByte (a ++ b) i = if i < a.size then baByte a i else baByte b (i-a.size) := by
  rw [append]
  change (if h : i < (a.data ++ b.data).size then (a.data ++ b.data)[i] else 0) =
    (if i < a.data.size then (if h : i < a.data.size then a.data[i] else 0)
     else if h : i-a.data.size < b.data.size then b.data[i-a.data.size] else 0)
  by_cases ha : i < a.data.size
  · rw [ite_eq_left ha,dite_eq_left ha,dite_eq_left (by rw [Array.size_append]; omega),
      Array.getElem_append_left ha]
  · rw [ite_eq_right ha]
    by_cases hb : i-a.data.size < b.data.size
    · rw [dite_eq_left hb,dite_eq_left (by rw [Array.size_append]; omega),
        Array.getElem_append_right (by omega)]
    · rw [dite_eq_right hb,dite_eq_right (by rw [Array.size_append]; omega)]

def zeros (n : Nat) := ByteArray.mk (Array.replicate n (0 : UInt8))

theorem size_zeros (n : Nat) : (zeros n).size = n := by
  change (Array.replicate n (0 : UInt8)).size = n
  rw [Array.size_replicate]

theorem byte_zeros (n i : Nat) : baByte (zeros n) i = 0 := by
  change (if h : i < (Array.replicate n (0 : UInt8)).size then
    (Array.replicate n (0 : UInt8))[i] else 0) = 0
  split
  · rw [Array.getElem_replicate]
  · rfl

def padded := littleEndianBytes 1 4 ++ zeros 1052

theorem padded_size : padded.size = 1056 := by
  rw [padded,size_append,size_zeros,show (littleEndianBytes 1 4).size = 4 by rfl]

theorem padded_byte (i : Nat) : baByte padded i = versioned i := by
  rw [padded,byte_append,byte_zeros,versioned,show (littleEndianBytes 1 4).size = 4 by rfl]
  by_cases small : i < 4
  · rw [ite_eq_left small]
    exact (by decide +kernel : ∀ j : Fin 4, baByte (littleEndianBytes 1 4) j.val =
        if 0 = j.val then 1 else 0) ⟨i,small⟩
  · rw [ite_eq_right small,ite_eq_right (by omega : 0 ≠ i)]

end Image
end Kernel.Proofs.Direct.Console.Payload
