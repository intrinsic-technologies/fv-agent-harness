import Kernel.Proofs.ChildKeepFrame

namespace Kernel.Proofs.Direct.ChildKeep
open X86.Machine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false

variable {a : Addr} {K : Addr → Prop} {r i : Nat}

theorem park_kstack (p : Addr) (hp : ParkKeep p) : ¬ StackCopy.KStack p := hp.kstack
theorem phys_kstack (p : Addr) (hp : PhysKeep p) : ¬ StackCopy.KStack p := hp.kstack

theorem phys_frame_away {n : Nat} (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x1240000) :
    ∀ i, i < n → ¬ PhysKeep (a + BitVec.ofNat 64 i) := by
  intro i lt hp
  apply hp.kstack
  unfold StackCopy.KStack
  rw [addr_sum _ _ (by omega)]
  omega

theorem PhysKeep.not_high (lo : 0x62a9e2 ≤ a.toNat) : ¬ PhysKeep a := by
  intro hp
  have := hp.bounds
  omega

theorem PhysKeep.not_pool {w : Kernel.Spec.World.InitialWorld} {v : UInt8} (h : SlotModel.HighCopy.PoolLog w a v) :
    ¬ PhysKeep a := by
  unfold SlotModel.HighCopy.PoolLog at h
  exact PhysKeep.not_high (by omega)

theorem PhysKeep.not_files (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat < 0x212960) :
    ¬ PhysKeep a := by
  rintro (h | h)
  · exact SysTransition.PhysKeep.not_files lo hi h
  have := h.bounds
  omega

theorem PhysKeep.not_meta (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat < 0x629300) :
    ¬ PhysKeep a := by
  rintro (h | h)
  · exact SysTransition.PhysKeep.not_meta lo hi h
  have := h.bounds
  omega

theorem PhysKeep.not_buffer (lo : 0x629980 ≤ a.toNat) (hi : a.toNat < 0x62a980) :
    ¬ PhysKeep a := by
  rintro (h | h)
  · exact SysTransition.PhysKeep.not_buffer lo hi h
  have := h.bounds
  omega

theorem PhysKeep.not_buf (hi : i < 4096) : ¬ PhysKeep (Pipe.buf + bump i) := by
  have := Pipe.buf_nat hi
  exact PhysKeep.not_buffer (by omega) (by omega)

theorem ParkKeep.not_buf (hi : i < 4096) : ¬ ParkKeep (Pipe.buf + bump i) :=
  fun hp => PhysKeep.not_buf hi hp.phys

theorem PhysKeep.not_offset {j k : Nat} (hj : j < 128) (hk : k < 8)
    (at_ : a.toNat = 0x211d60 + 24 * j + 16 + k) : ¬ PhysKeep a :=
  PhysKeep.not_files (by omega) (by omega)

theorem ParkKeep.not_offset {j k : Nat} (hj : j < 128) (hk : k < 8)
    (at_ : a.toNat = 0x211d60 + 24 * j + 16 + k) : ¬ ParkKeep a :=
  fun hp => PhysKeep.not_offset hj hk at_ hp.phys

end Kernel.Proofs.Direct.ChildKeep
