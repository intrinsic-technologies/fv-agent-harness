import Kernel.Proofs.ProcRecoveryLoadRole
import Kernel.Proofs.RoleLoaderRetain

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.PageTable Kernel.Spec.Elf Kernel.Proofs.KernelObjects.ElfLoader RoleLoader UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {i : Fin 16} {s info va : Addr} {x y z : View} {w : InitialWorld} {r : Role}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem BootPost.mappedByte (post : BootPost i s info x y) (small : Small va)
    (mapped : Mapped y.ram i va) :
    userByteAddress y.ram i va.toNat true (physical i va) ∧
    ∃ v, peek y.ram (physical i va) = some v := by
  have byte := mapped.byte small post.space.tree.holds
  exact ⟨byte,Option.isSome_iff_exists.mp (post.space.backed _ (userByteAddress_in_slot byte))⟩

variable [Kernel.Proofs.NetworkConfig]

theorem BootPost.entryByte (post : BootPost r.slot 0x123fef0 0x123ff50 y z)
    (h : RetainedElf w r x y) (e : Entry y.ram 0x123ff50) :
    let ip := bump (elfEntry (r.bytes w))
    0x100000000 ≤ ip.toNat ∧ ip.toNat < 0x102000000 ∧
    Mapped z.ram r.slot ip ∧ userByteAddress z.ram r.slot ip.toNat true (physical r.slot ip) ∧
    ∃ v, peek z.ram (physical r.slot ip) = some v := by
  obtain ⟨_,ready⟩ := h.ready
  have limit := validatedElf_entry_brk_bounds ready.caller.valid
  have eq : bump (elfEntry (r.bytes w)) = memLoad y.ram 0x123ff50 64 := by
    rw [← h.entry]; simp [bump]
  dsimp only
  rw [eq]
  obtain ⟨small,mapped⟩ := post.entry ready.caller e
  exact ⟨limit.1,limit.2.1,mapped,post.mappedByte small mapped⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
