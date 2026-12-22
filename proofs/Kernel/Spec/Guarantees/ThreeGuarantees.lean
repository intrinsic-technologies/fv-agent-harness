import Kernel.Spec.Guarantees.BootConsole
import Kernel.Spec.Guarantees.BootPreparation
import Kernel.Spec.Guarantees.DeviceConfinement
import Kernel.Spec.Guarantees.IngressIsolation
import Kernel.Spec.Guarantees.MacAdoption
import Kernel.Spec.Guarantees.Network
import Kernel.Spec.Guarantees.NetworkTransportIsolation
import Kernel.Spec.Guarantees.PostGrubIngress
import Kernel.Spec.Guarantees.StartupPageConfinement
import Kernel.Spec.Guarantees.UserCopy

/-! Only unbounded progress requires the run to stay covered forever. -/

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees

/-- Not claimed:
- That any file content or key stays secret for a whole run.
- Anything separate about cumulative transmit volume or no-refund accounting.
- What payload slot 0 sends to the allowed destination once framing, headers, checksums and
  transmit authority pass; TLS, service honesty, receive-sender provenance, or cloud-control-plane
  authentication of ENA's `GET_FEATURE` MAC reply.
- That some run actually sends and receives frames.

Trusted: dynamic execution coverage, the x86-64 model, the hand-written ENA model, PAT/MTRR values
read on two `c6i.metal` servers with unmodeled `SMRR`/`PRMRR` non-overlap, GRUB and the 32-bit
bootstrap before `long_entry`, a single logical CPU, the operator's choice of network destination,
the provider/observer model, an uncertified `getrandom` GRUB `seed=`, and no microarchitectural or
timing side-channel resistance. -/
structure EgressGuarantee (pin : KernelArtifact) (d : Destination) (addr : BitVec 64) : Prop where
  image       : KernelImage pin d
  egress      : EgressContainment pin
  macAdoption : MacAdoption pin d addr
  bootConsole : BootConsolePolicy pin d

/-- Not claimed:
- Coverage ends before the first tagged unimplemented user attempt. Trusts the x86-64 model, a single
  logical CPU and the hand-written ENA model (for how the card derives addresses, not for
  confinement).
- `UserCopyConfinement` says where the copy routines store, not which bytes they copy or whose
  memory a copy from a program reads. It is not about secrecy, pipes or files, kernel stores
  outside the three routines (`exec` image loading, page clearing, `fork`), or what the 256-byte
  stack window holds.
- That kernel work done for one program (`exec`, `fork`, page clearing, a copy that reads from the
  wrong program) stays out of the memory of other programs that are not the service.
- That slot 0 does not disclose `privatePage` bytes after entering user mode or send arbitrary
  payload to its allowed destination or controller pipes; which executable is in each slot
  (`ValidUserElf` is universally quantified); two-run statements across the raw GRUB module-copy
  prefix.
- Preemption fairness, starvation freedom across slots, cache, speculation and timing
  side-channel resistance, or `getrandom` GRUB `seed=` entropy, secrecy or erasure. -/
structure ConfinementGuarantee (pin : KernelArtifact) (d : Destination) : Prop where
  confinement     : MemoryConfinement pin awsInterruptProfile
  transport       : ∀ sig : SignalSchedule, NetworkTransportIsolation pin sig
  startupPageConfinement : StartupPageConfinement pin d
  bootPreparation : BootPreparation pin d
  device          : DeviceConfinement pin
  userCopy        : ∀ sig : SignalSchedule, UserCopyConfinement pin awsInterruptProfile sig

/-- Not claimed:
- `allowedIngressFrame` checks L2/L3/L4 header addresses and checksums only: no receive-sender
  provenance, TLS, or replay protection.
- Rejected arrivals are compared with equal-length rejected arrivals, not with silence.
- NMI delivery and offline and failed-boot paths are untested on physical hardware. Ring wrap and
  ENA teardown and fault paths were tested there only in part, by test programs and not by this
  kernel. Multi-core SMP, preemption fairness, power-off and reset, and cache, speculation and
  timing side channels are not modeled. -/
structure IngressGuarantee (pin : KernelArtifact) : Prop where
  robustness : IngressRobustness pin awsInterruptProfile
  isolation  : IngressIsolation pin awsInterruptProfile
  postGrub   : PostGrubIngress pin

end Kernel.Spec.Guarantees.Definitions
