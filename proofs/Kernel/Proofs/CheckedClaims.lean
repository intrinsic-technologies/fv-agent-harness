import Kernel.Proofs.Checked.BootConsole
import Kernel.Proofs.Checked.Ingress
import Kernel.Proofs.Checked.MacAdoption
import Kernel.Proofs.Checked.Memory
import Kernel.Proofs.Checked.Preparation
import Kernel.Proofs.Checked.StartupPageConfinement
import Kernel.Proofs.Checked.Transport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Checked

open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false

structure Results : Prop where
  egress : Kernel.Proofs.Checked.selectedEgressContainment
  memory : Kernel.Proofs.Checked.selectedMemoryConfinement
  ingress : Kernel.Proofs.Checked.selectedIngressRobustness
  isolation : Kernel.Proofs.Checked.selectedIngressIsolation
  transport : Kernel.Proofs.Checked.selectedNetworkTransportIsolation
  boot : Kernel.Proofs.Checked.selectedBootPreparation
  mac : Kernel.Proofs.Checked.selectedMacAdoption
  startupPageConfinement : Kernel.Proofs.Checked.selectedStartupPageConfinement
  console : Kernel.Proofs.Checked.selectedBootConsolePolicy

end Kernel.Proofs.Checked
