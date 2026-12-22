import Harness.Proofs.Window.Copy
import Harness.Proofs.Window.Loads

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

open JobChannel.CoreTransfer

variable {a : Home} {live : Present} {pos len size : Nat} {v : Address}
  {m m' : Ram} {b d : Bytes}

theorem Within.other {u : Address} (w : Within a v.toNat len m m')
    (sp : Span live v.toNat len) (miss : ∀ i < len, bump v i ≠ u) :
    PhysicalMemory.read (virtual a live m') u = PhysicalMemory.read (virtual a live m) u := by
  cases eq : (view a live).vaToPa u with
  | none => simp [PhysicalMemory.read,eq]
  | some p =>
    rw [mapped_read _ eq,mapped_read _ eq]
    apply w
    intro i lt dst
    exact miss i lt (unique_byte (reaches_byte a sp lt) (dst.symm ▸ eq))

theorem advanced (s : Span live v.toNat len) {k : Nat} (hk : k ≤ len) :
    (bump v k).toNat = v.toNat+k := by
  have bound : v.toNat+len < 2^64 := by
    by_cases empty : len = 0
    · rw [empty,Nat.add_zero]; exact v.isLt
    · exact no_wrap s (by omega)
  rw [bump,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := k) (by omega),
    Nat.mod_eq_of_lt (by omega)]

end JobChannel.Startup.Window
