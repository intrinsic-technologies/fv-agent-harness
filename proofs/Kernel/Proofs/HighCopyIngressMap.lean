import Kernel.Proofs.FamilyForkCopy

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem zoffset_add (d : Addr) (i j : Nat) : ZeroPage.offset d i + bump j = d + bump (8*i+j) := by
  unfold ZeroPage.offset bump
  rw [BitVec.add_assoc,BitVec.ofNat_add]

theorem slotByte {u : Fin 16} {d : Addr} {n : Nat}
    (lo : (c6iMetalLayout.slotBase u).toNat ≤ d.toNat)
    (hi : d.toNat+n ≤ (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u)
    {i : Nat} (hin : i < n) : (c6iMetalLayout.slotRange u).contains (d + bump i) := by
  change (c6iMetalLayout.slotBase u).toNat ≤ (d+bump i).toNat ∧
    (d+bump i).toNat < (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u
  have := (HighCopy.slot u lo hi).hi
  unfold bump
  rw [addr_sum _ _ (by omega)]
  omega

section map
open Kernel.Proofs.Direct.UserMap
variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem frameOff (s : Fin 16) (va : Addr) (hd : (dir va).val < 32) (ne : s ≠ 0)
    (k : Nat) (hk : k < 4096) :
    ¬ Kernel.Spec.PageTable.privatePage.contains (frameBase s va + bump k) := by
  obtain ⟨_,⟨_,lo,hi⟩,_⟩ := SlotMap.base4K_geometry s hd (idx va)
  exact UserImage.slot_off ne (slotByte lo hi hk)

end map

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

namespace SlotModel.SysTransition

theorem storeImm_private (p : Addr) (rex : UInt8) (am : AddrMode) (v : BitVec 32) (x : View)
    (off : ∀ i, i < 8 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i)) :
    _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PrivateLocal
      (_root_.Kernel.Proofs.Direct.SlotModel.HighCert.Form.storeImm p rex am v) x := by
  intro m fr g
  change _root_.Kernel.Proofs.Direct.SlotModel.HighCert.Store x.ram
    (x.ea am (7+am.tail.length)) p 8 at g
  exact ⟨_root_.Kernel.Proofs.Direct.SlotModel.SysTransition.region_private g off fr,fun _ => rfl⟩

end SlotModel.SysTransition

slot_rule HighCert.slotByte
end Kernel.Proofs.Direct.SlotModel
