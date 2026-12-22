import Kernel.Proofs.EntryRestoreRepPlan
import Kernel.Proofs.ConsoleRunController

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i k : Nat} {a b c : PlatformState} {o : StepObs}

theorem stagingInBoot {p : Addr} (hp : Console.Staging p) : boot.area p := by
  have := Console.Staging.bounds hp
  rw [boot_area]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Witness.barFrame {j : Wipe} (h : Witness w e sig j i k a c o) :
    Console.BarFrame e sig k a :=
  ⟨h.ready.precise.ready.events,_,h.step.ram,h.bar⟩

theorem Exit.pageInputs (h : Exit w e .page b c) :
    Frame Inputs b.cpu.external c.cpu.external := by
  refine h.keep.mono fun p hp => ⟨?_,Inputs.stable h.ready.cpu.world hp⟩
  intro hit
  have low : p.toNat < 2^30 := Support.low (.inr (.inr hp))
  change 0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000 at hit
  omega

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
