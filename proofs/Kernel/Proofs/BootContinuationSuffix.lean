import Kernel.Proofs.ConsoleRunTx
import Kernel.Proofs.RegistryEntry
import Kernel.Proofs.RegistryUser

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c model : PlatformState} {i entry : Nat} {m n : Ram} {p : Addr}
  {dest : Destination} {rs outer : Regs} {bytes : List UInt8} {report : List Uart.Write}

private theorem retained (h : Registry.nicFixed w p) (off : ¬ UartMemory p) :
    Console.Tx.Retained w p := by
  refine ⟨⟨h.1,?_⟩,off⟩
  have stack := h.2.2.1
  unfold Window at *
  omega

theorem loaderRetained (hw : valid w) (hp : Registry.loaderBytes p) :
    Console.Tx.Retained w p := by
  apply retained (Registry.loader_fixed hw hp)
  change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
  rcases hp with area | load | layout
  · unfold RoleLoader.Area at area
    omega
  · have := Registry.loading_bounds load
    omega
  · have := Registry.layout_control_bounds layout
    omega

theorem bootRetained (hw : valid w) (hp : Registry.bootBytes p) :
    Console.Tx.Retained w p := by
  rcases hp with byte | ist
  · apply retained (Registry.slot_fixed hw byte)
    change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    rcases byte with (table | desc) | ⟨i,slot⟩
    · unfold BootPT.area at table
      omega
    · unfold Descriptors.Area at desc
      omega
    · have := UserState.slot_high slot
      omega
  · apply retained (Registry.exception_fixed hw (.inr ist))
    change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold Window at ist
    omega

theorem outerRetained (hw : valid w) (hp : Window 0x123ffa8 56 p) :
    Console.Tx.Retained w p := by
  have outside : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    unfold NicMemory
    rw [nic_addr hw]
    change ¬ DeviceSafe p
    unfold DeviceSafe Window at *
    omega
  refine ⟨⟨⟨?_,fun hit => outside
    (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩,?_⟩,?_⟩
  · rw [InterruptFrame.inside]
    unfold Window at hp
    omega
  · unfold Window at *
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold Window at hp
    omega

end Kernel.Proofs.Direct.BootPair
