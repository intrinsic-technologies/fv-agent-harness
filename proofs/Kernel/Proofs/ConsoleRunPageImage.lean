import Kernel.Proofs.ConsoleRunPageBytes
import Kernel.Proofs.LoaderSpanMemory

namespace Kernel.Proofs.Direct.Console.Payload
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {b : PlatformState} {w : InitialWorld} {up : Bool}

namespace Image

def tagged (mac : MacAddr) (up : Bool) :=
  padded ++ (if up then mac else zeroMac).toBytes

theorem tagged_size (mac : MacAddr) (up : Bool) :
    (tagged mac up).size = 1062 := by
  rw [tagged,size_append,padded_size]
  rfl

theorem mac_byte (mac : MacAddr) (up : Bool) (i : Nat) (lt : i < 6) :
    baByte (if up then mac else zeroMac).toBytes i = deviceByte mac up i := by
  cases up with
  | true => rfl
  | false =>
    exact (by decide +kernel : ∀ j : Fin 6, baByte zeroMac.toBytes j.val = 0) ⟨i,lt⟩

theorem page_size (w : InitialWorld) (up : Bool) :
    (startPage w.deviceMac up).size = 4096 := by
  change (tagged w.deviceMac up ++ zeros 3034).size = 4096
  rw [size_append,tagged_size,size_zeros]

theorem page_byte (w : InitialWorld) (up : Bool) (i : Nat) :
    baByte (startPage w.deviceMac up) i =
      if 1056 ≤ i ∧ i < 1056+6 then deviceByte w.deviceMac up (i-1056)
      else versioned i := by
  change baByte (tagged w.deviceMac up ++ zeros 3034) i = _
  rw [byte_append,tagged_size,byte_zeros]
  by_cases hi : i < 1062
  · rw [ite_eq_left hi,tagged,byte_append,padded_size]
    by_cases lo : i < 1056
    · rw [ite_eq_left lo,padded_byte i,ite_eq_right (by omega : ¬ (1056 ≤ i ∧ i < 1056+6))]
    · rw [ite_eq_right lo,ite_eq_left (by omega : 1056 ≤ i ∧ i < 1056+6)]
      exact mac_byte _ _ _ (by omega)
  · rw [ite_eq_right hi,ite_eq_right (by omega : ¬ (1056 ≤ i ∧ i < 1056+6)),versioned,
      ite_eq_right (by omega : 0 ≠ i)]

end Image

theorem MacAt.contents (h : MacAt w.deviceMac up 6 b) :
    LoaderSpan.Contents b.cpu.external privatePage.base
      (startPage w.deviceMac up) := by
  apply LoaderSpan.Contents.of_bytes
  · rw [Image.page_size]
    decide
  intro i hi
  have lt := hi
  rw [Image.page_size] at lt
  have eq := h i lt
  rw [← Image.page_byte w up i,baByte,dite_eq_left hi] at eq
  exact eq

theorem MacAt.image (h : MacAt w.deviceMac up 6 b) :
    ramReadBytes b.cpu.external privatePage.base 4096 = startPage w.deviceMac up := by
  have read := h.contents.read
  rw [Image.page_size] at read
  exact read

end Kernel.Proofs.Direct.Console.Payload
