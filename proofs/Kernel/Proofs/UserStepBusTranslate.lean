import Kernel.Proofs.UserAccessByte
import Kernel.Proofs.UserAccessMappedPath
import Kernel.Proofs.PageAccess
import Kernel.Spec.Machine.Virtual

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open JobChannel.Startup.Window (IsMapped startVA)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def slotByte (i : Fin 16) (v : Nat) : Addr :=
  c6iMetalLayout.slotBase i + BitVec.ofNat 64 (v - startVA)

def Window (live : JobChannel.Startup.Window.Present) (i : Fin 16) (m : Ram) : Prop :=
  ∀ v, IsMapped live v → ∃ w, userByteAddress m i v w (slotByte i v)

theorem slotByte_add (i : Fin 16) {v : Nat} (lo : startVA ≤ v) (k : Nat) :
    slotByte i v + BitVec.ofNat 64 k = slotByte i (v + k) := by
  unfold slotByte
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← Nat.sub_add_comm lo]

theorem ram_of_slot {i : Fin 16} {p : Addr} (h : (c6iMetalLayout.slotRange i).contains p) :
    Cache.RamAddress p := by
  have := UserState.slot_high h
  unfold Cache.RamAddress Cache.device
  omega

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {l : Address_Translation}
  {live : JobChannel.Startup.Window.Present} {w : Bool} {p : Addr}

theorem translate (h : UserState.Hardware inst i s) (hu : UserAccess.User l)
    (access : Memory_Access_Type)
    (hit : userByteAddress s.external.ram i l.linear_address.toNat w p) :
    (Translate l access).run s = (.ok (UserAccess.userWB l p),s) := by
  have path := UserAccess.mappedPath h.focus.tree hit
  rw [← h.root] at path
  exact UserAccess.mapped h.machine hu access path (ram_of_slot (userByteAddress_in_slot hit))

theorem single (h : UserState.Hardware inst i s) (win : Window live i s.external.ram)
    (hu : UserAccess.User l) (access : Memory_Access_Type) (pos : 0 < l.num_bytes)
    (fit : (l.linear_address.toNat : Int) % 4096 + l.num_bytes ≤ 4096)
    (mapped : IsMapped live l.linear_address.toNat) :
    (Translate_Linear_To_Physical.interpreted l access).run s =
      (.ok (singleTranslation l (UserAccess.userWB l (slotByte i l.linear_address.toNat))),s) := by
  obtain ⟨_,hit⟩ := win _ mapped
  exact Walk.single h.machine.cr0 pos fit (translate h hu access hit)

theorem cross (h : UserState.Hardware inst i s) (win : Window live i s.external.ram)
    (hu : UserAccess.User l) (access : Memory_Access_Type) (pos : 0 < l.num_bytes)
    (over : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes)
    (first : IsMapped live l.linear_address.toNat)
    (second : IsMapped live (secondPageAccess l).linear_address.toNat) :
    (Translate_Linear_To_Physical.interpreted l access).run s =
      (.ok (splitTranslation l
        (UserAccess.userWB (firstPageAccess l) (slotByte i l.linear_address.toNat))
        (UserAccess.userWB (secondPageAccess l)
          (slotByte i (secondPageAccess l).linear_address.toNat))),s) := by
  have hu₁ : UserAccess.User (firstPageAccess l) := ⟨hu.priv,hu.shadow⟩
  have hu₂ : UserAccess.User (secondPageAccess l) := ⟨hu.priv,hu.shadow⟩
  obtain ⟨_,hit₁⟩ := win _ first
  obtain ⟨_,hit₂⟩ := win _ second
  exact Walk.cross h.machine.cr0 pos over (translate h hu₁ access hit₁)
    (translate h hu₂ access hit₂)

omit inst in
theorem single_byte (lo : startVA ≤ l.linear_address.toNat) (k : Nat) :
    Bindings.PhysicalAccess.physicalByteAddress
        (singleTranslation l (UserAccess.userWB l (slotByte i l.linear_address.toNat))) k =
      slotByte i (l.linear_address.toNat + k) :=
  slotByte_add i lo k

end Kernel.Proofs.Direct.UserStepBus
