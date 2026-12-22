import Kernel.Spec.CoveredRun.Roles
import Kernel.Spec.Guarantees.ConfiguredCheck
import Kernel.Spec.Guarantees.PremiseChecks

set_option warn.sorry false

/-!
# The statements proved about the kernel

The first three guarantees apply to every permitted network destination and every
covered prefix of a boot of that image. The boot can use any three program files
the loader accepts (`ValidUserElf`) and any interrupt schedule. Their code and data
are unconstrained. A fourth statement gives a boot of the pinned kernel that reaches
user mode.

The last two statements give the full execution guarantees and their boot premises
for every permitted network destination, including the pinned one.
`configured` in `Kernel/Spec/Guarantees/Configured.lean` says which bytes can change.

This is the challenge for `lake comparator --config comparator.kernel.json`.
It imports only the specification. `Kernel.Proofs` proves the same six theorems independently.
-/

namespace Kernel.Statements
open Kernel.Spec.CoveredRun Kernel.Spec.PinnedKernel
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

/-- “Every frame the network card emits passes the filter, so it goes only to the
configured endpoint. Every transmit trigger is written inside a network send call
made by the original service process (slot 0), and the frames emitted are the
frames those calls published, in order.” -/
theorem egressGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t → FramesFromService r t := by sorry

/-- “Roles. Whenever a program is about to run, it is a live process and its mappings
stay inside its own slot. Among live processes only slot 0 has the network right,
and slots 0 and 2 have no file right and no fork right. Only the owning role holds
each end of the original boot pipes, with the kernel's close-on-exec flag set.

Reads. No user instruction's result depends on the kernel's code and data, the kernel
stacks, the memory that holds file contents, another slot's memory, or another slot's page tables.
The comparison keeps the running slot's page tables, the kernel's shared page tables,
the processor's descriptor tables and the memory of the network card and console fixed.
This user-mode comparison leaves kernel copies during system calls unspecified.

Token file. Unless the kernel runs in the service address space, changing only
the bytes of `/secret/api_token` preserves the complete step observation and
the entire next state outside the file's payload.

Writes. Every CPU store on a user step, even one that writes back the same byte,
lands in its own slot or, on entry to the kernel, in the trap frame or the frame of
a delivered non-maskable interrupt. The network card writes only its own memory.

Kernel safety. Kernel read-only bytes stay intact, maskable interrupts stay off,
the kernel runs only its own code, and there is always a next step or the one named
user-mode gap.” -/
theorem confinementGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t →
    RoleRights r t ∧ HiddenReadsConfined r t ∧ WritesConfined r t ∧ KernelSafeAt r t ∧
    TokenFileIsolated r t := by sorry

/-- “Replace any rejected incoming frames with other rejected frames of the same
length that the card handles the same way. All sixteen user slots, the privilege
level, user CPU state, live accepted receive data and every output stay the same
at every step.” -/
theorem ingressGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t → RejectedFramesIsolated r t := by sorry

/-- “A boot of the pinned kernel takes a covered step from user mode. This does
not show that a user instruction runs, that a frame is sent, or that a frame is rejected.” -/
theorem pinnedBootReachesUserMode :
  ∃ (r : Run pinnedKernel) (t : Nat), r.Covered (t + 1) ∧ (r.state t).cpu.CPL = 3 := by sorry

/-! ### Full guarantees for every permitted network destination -/

/-- All three execution guarantees hold for every permitted image. They cover
MAC adoption, boot console writes, startup page isolation, user-copy bounds and
execution from the post-GRUB entry as well as network and memory isolation. -/
theorem fullGuarantees :
  ∀ d, Permitted d → ConfiguredGuarantees d := by sorry

/-- The boot premises of the execution guarantees can be met for every permitted image. -/
theorem fullGuaranteePremisesInhabited :
  ∀ d, Permitted d → PremisesInhabited (configured d) := by sorry

end Kernel.Statements
