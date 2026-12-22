import Kernel.Proofs.UserStateAccess
import Kernel.Proofs.UserStateService

namespace Kernel.Proofs.Direct.UserState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {b : PlatformState} {m n : Ram} {p : Addr} {i j k l : Fin 512}
variable {leaf : UserLeaf} {perm : Bool} {va : Nat} {u : UInt8}

theorem Focus.address_frame (h : Focus s m) (f : Frame (Reads s) m n) :
    userByteAddress n s va perm p ↔ userByteAddress m s va perm p := by
  unfold userByteAddress
  rw [h.va_frame f va]

theorem Focus.value_frame (h : Focus s m) (f : Frame (Reads s) m n) :
    userMappedByte n va u s ↔ userMappedByte m va u s := by
  unfold userMappedByte
  constructor
  · rintro ⟨w,p,mapped,read⟩
    have eq := f p (.inl (userByteAddress_in_slot mapped))
    exact ⟨w,p,(h.address_frame f).mp mapped,eq.symm.trans read⟩
  · rintro ⟨w,p,mapped,read⟩
    have eq := f p (.inl (userByteAddress_in_slot mapped))
    exact ⟨w,p,(h.address_frame f).mpr mapped,eq.trans read⟩

end Kernel.Proofs.Direct.UserState
