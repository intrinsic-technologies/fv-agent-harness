import Kernel.Proofs.RegistryUser
import Kernel.Proofs.RoleLoaderUnmap
import Kernel.Proofs.RegistryEntry

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {i : Fin 16} {s ret entry sp p : Addr} {x y z : View} {count : Nat}

theorem SlotMemory.afterElfCall (h : SlotMemory x.ram) (call : RoleLoader.ElfCall i s ret x y)
    (stack : RoleLoader.CommitStack s) : SlotMemory y.ram := by
  apply h.rebuild (s := i) (UserState.Tree.of_installed call.installed)
  refine call.frame.mono fun q hq => ⟨?_,hq.2,?_⟩
  · have := slot_bounds hq.1
    have lo := stack.lo
    have hi := stack.hi
    unfold Window
    omega
  · have := slot_bounds hq.1
    unfold Window
    rw [UserMap.count_nat]
    omega

theorem BootMemory.afterElfCall (h : BootMemory x.ram) (call : RoleLoader.ElfCall i s ret x y)
    (stack : RoleLoader.CommitStack s) : BootMemory y.ram := by
  refine ⟨h.toSlotMemory.afterElfCall call stack,h.exceptions.frame (call.frame.mono ?_)⟩
  intro q hq
  have := exception_bounds hq
  have lo := stack.lo
  have leaf := (SlotInit.bounds i 3 (by decide)).1
  unfold RoleLoader.OutsideUnmap UserMap.leaves Window
  rw [UserMap.count_nat]
  omega

theorem elf_frame (call : RoleLoader.ElfCall i s ret x y) (stack : RoleLoader.CommitStack s) :
    Frame loaderBytes x.ram y.ram := by
  apply call.frame.mono
  intro q hq
  have lo := stack.lo
  have leaf := (SlotInit.bounds i 3 (by decide)).1
  rcases hq with area | load | layout
  · unfold RoleLoader.Area at area
    unfold RoleLoader.OutsideUnmap UserMap.leaves Window
    rw [UserMap.count_nat]
    omega
  · have := loading_bounds load
    exact ⟨by unfold Window; omega,(loading_outside_reset i lo load).2⟩
  · have := layout_control_bounds layout
    unfold RoleLoader.OutsideUnmap UserMap.leaves Window
    rw [UserMap.count_nat]
    omega

theorem Loading.afterElfCall (h : Loading count x.ram) (call : RoleLoader.ElfCall i s ret x y)
    (stack : RoleLoader.CommitStack s) : Loading count y.ram :=
  h.frame ((elf_frame call stack).mono fun _ hp => .inr (.inl hp))

end Kernel.Proofs.Registry
