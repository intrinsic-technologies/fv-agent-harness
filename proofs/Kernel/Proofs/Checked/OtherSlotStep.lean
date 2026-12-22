import Kernel.Proofs.Checked.Interrupts
import Kernel.Spec.PageTable

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

def OtherSlotStep (env : PlatformEnv) (s : PlatformState) : Prop :=
  ∀ i : Fin 16, c6iMetalLayout.activeSlotOfCR3 s.cpu.CR3 = some i → i ≠ 0 →
    ∀ other : Ram,
      SameBacking other s.cpu.external →
      AgreeOutside privatePage.contains other s.cpu.external →
      StepResultAgreesOutside privatePage.contains (Kernel.Proofs.Checked.Platform.step env s)
        (Kernel.Proofs.Checked.Platform.step env { s with cpu := { s.cpu with external := other } }) ∧
      ∃ a b, retiredMemory env s = some a ∧
        retiredMemory env { s with cpu := { s.cpu with external := other } } = some b ∧
        AgreeOutside privatePage.contains a b

end Kernel.Proofs.Checked
