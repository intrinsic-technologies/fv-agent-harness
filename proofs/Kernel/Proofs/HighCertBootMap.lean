import Kernel.Proofs.HighCertBootMapStores
import Kernel.Proofs.HighCertBootCopy

namespace Kernel.Proofs.Direct.HighCertBoot.Mapping
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boot_map_check map_checked
boot_map_check restore_map
boot_map_check locate_page
boot_map_check branch_page
boot_map_check page_to_branch
boot_map_check prepare_zero
boot_map_check after_zero
boot_map_check map_existing

boot_map_check lookup_return
boot_map_check lookup_zero
boot_map_check load_pte
boot_map_check test_pte
boot_map_check Tested.hole
boot_map_check Tested.success
boot_map_check translate_small_tail
boot_map_check translate_small
boot_map_check va_small
boot_map_check va_mapped
boot_map_check boot_roles_va

end Kernel.Proofs.Direct.HighCertBoot.Mapping

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction HighCertBoot.Mapping.page_to_branch
boundary_direction HighCertBoot.Mapping.prepare_zero
boundary_direction HighCertBoot.Mapping.after_zero
boundary_direction HighCertBoot.Mapping.map_existing
boundary_direction HighCertBoot.Mapping.va_mapped
boundary_direction HighCertBoot.Mapping.boot_roles_va

theorem Guard.va_mapped {s : Fin 16} {va sp ret : Addr} {x : View}
    (h : VaCaller s va sp ret x) (small : Small va) (m : Mapped x.ram s va) :
    Guard 46 x (fun y => Translated s va sp ret x y ∧
      y.regs[0] = c6iMetalLayout.slotBase s + (va-0x100000000)) :=
  Checked.HighCertBoot.Mapping.va_mapped h small m

theorem Guard.boot_roles_va {x : View}
    (h : VaCaller 0 0x103ef0000 0x123ffc8 0x20812c x)
    (m : Mapped x.ram 0 0x103ef0000) :
    Guard 46 x (fun y => Translated 0 0x103ef0000 0x123ffc8 0x20812c x y ∧
      y.regs[0] = Kernel.Spec.PageTable.privatePage.base) :=
  Checked.HighCertBoot.Mapping.boot_roles_va h m

end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Registry.PC.High.Guard
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct Kernel.Proofs.Direct.UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {s : Fin 16} {va sp ret : Addr} {x y : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem zero_map_frame (hw : valid w) (h : MapCaller s va sp ret x) (c : PageCall s va sp x y)
    (log : ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    Guard w D J 2061 y (PageZero s va sp x) := by
  have stack : Inside Workspace (bottom sp) 16 := by
    simpa using h.area.sub 0 16 (by decide)
  have back : UserRun.SlotBacked y.ram s := c.mem.symm ▸ h.saved_back
  have hs : 0x1220000 ≤ (bottom sp).toNat := by
    have := h.bottom_nat
    have := h.room
    omega
  exact (Guard.zero_small_with hw c.pc c.rsp stack back h.small.dir_lt (idx va) c.arg hs log).weaken
    fun _ post => c.zeroed h post

theorem map_page (hw : valid w) (h : MapCaller s va sp ret x)
    (log : memLoad x.ram (pte s va) 64 = 0 → ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    Guard w D J (mapCost x.ram s va) x (MapPost s va sp ret x) := by
  unfold mapCost
  refine (Guard.ofGuard (LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.page_to_branch h)).bind
    fun _ a => ?_
  split
  · rename_i hole
    refine (Guard.ofGuard (LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.prepare_zero
      h a hole)).bind (k := 2071) fun _ c => ?_
    exact (zero_map_frame hw h c (log hole)).bind (k := 10) fun _ z =>
      Guard.ofGuard (LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.after_zero h z hole)
  · exact Guard.ofGuard (LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.map_existing h a ‹_›)

end Kernel.Proofs.Registry.PC.High.Guard
