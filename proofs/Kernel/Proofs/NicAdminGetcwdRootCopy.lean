import Kernel.Proofs.NicAdminGetcwdCopied
import Kernel.Proofs.SlotStackPublicCopy
import Kernel.Proofs.UserCopyRunLowPolicy
import Kernel.Proofs.SysTransitionReadStores

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem getcwdDropWorkspace {w : InitialWorld} {C : Prop} {K D : Addr → Prop}
    {J : Addr → UInt8 → Prop} {n : Nat} {y : View} {Q : View → Prop}
    (h : HighCert.ATrackTP w C K D (fun a v => Workspace a ∨ J a v) n y Q) :
    HighCert.ATrackTP w C K D J n y Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tame _ ih => exact .issue site ip g st tame ih
  | memory site pub priv ip g jr st tame _ ih =>
    exact .memory site pub priv ip g (fun s p v mem nw => (jr s p v mem nw).resolve_left nw)
      st tame ih

theorem copyKept {i : Fin 16} {q : Addr} {n : Nat} {x y : View}
    (fr : Frame (fun p => ¬ Direct.UserCopy.Bulk.scratch 0x123fe60 p ∧
      ¬ Direct.UserCopy.Bulk.dest true i q n p) x.ram y.ram)
    (a : Addr) (lo : 0x123feb0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    memLoad y.ram a 64 = memLoad x.ram a 64 := by
  apply fr.load
  refine ⟨by omega,by omega,fun p l u => ⟨?_,?_⟩⟩
  · unfold Direct.UserCopy.Bulk.scratch Window
    rw [show ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 from rfl]
    omega
  · intro d
    have c : (c6iMetalLayout.slotRange i).contains p := by
      simpa [Direct.UserCopy.Bulk.dest] using d
    have := Direct.UserCopy.Bulk.slot_high c
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
