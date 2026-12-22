import Kernel.Proofs.FlowCertTransportEarlyHighFill

namespace Kernel.Proofs.Direct.NetRun.Early.High.Guard
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct Kernel.Proofs.Direct.UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {s : Fin 16} {va sp ret : Addr} {x y : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.page_to_branch
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.prepare_zero
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.after_zero
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.map_existing
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.va_mapped
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.boot_roles_va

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
  refine (Guard.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.page_to_branch h)).bind
    fun _ a => ?_
  split
  · rename_i hole
    refine (Guard.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.prepare_zero
      h a hole)).bind (k := 2071) fun _ c => ?_
    exact (zero_map_frame hw h c (log hole)).bind (k := 10) fun _ z =>
      Guard.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.after_zero h z hole)
  · exact Guard.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.Mapping.map_existing h a ‹_›)

end Kernel.Proofs.Direct.NetRun.Early.High.Guard
