import Kernel.Proofs.UserMapRunAccess

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
variable {b c : PlatformState} {x y : View} {m : Ram} {s t : Fin 16}
variable {va v sp bp ret : Addr} {a : Nat} {u : UInt8}

theorem value_bound (h : userMappedByte m a u s) : a < 2^64 := by
  obtain ⟨_,_,hit,_⟩ := h
  unfold userByteAddress at hit
  split at hit
  · have hi := hit.2.2.1
    unfold USER_VA_BASE userWindowSize at hi
    omega
  · have hi := hit.2.1.2
    have cap : hugeBytes s ≤ 32 * 2^30 := Nat.min_le_left _ _
    unfold hugeVaBase at hi
    omega
  · contradiction

theorem value_iff (tree : UserState.Tree m s) (v : Addr) (u : UInt8) :
    userMappedByte m v.toNat u s ↔ translatePA m s v ≠ 0 ∧
      peek m (translatePA m s v) = some u := by
  constructor
  · rintro ⟨wr,p,hit,read⟩
    obtain ⟨_,eq,nz⟩ := (translate_iff tree).mp hit
    subst p
    exact ⟨nz,read⟩
  · rintro ⟨nz,read⟩
    exact ⟨true,_,translate_byte tree nz,read⟩

theorem Translated.value (r : Translated s va sp ret x y) (tree : UserState.Tree x.ram s)
    (u : UInt8) : userMappedByte x.ram va.toNat u s ↔
      y.regs[0] ≠ 0 ∧ peek x.ram y.regs[0] = some u := by
  rw [r.result,value_iff tree]

theorem LiveTranslation.value (r : LiveTranslation s va sp ret x y) (u : UInt8) :
    userMappedByte y.ram va.toNat u s ↔ y.regs[0] ≠ 0 ∧ peek y.ram y.regs[0] = some u := by
  rw [r.current,value_iff r.tree]

end Kernel.Proofs.Direct.UserMap
