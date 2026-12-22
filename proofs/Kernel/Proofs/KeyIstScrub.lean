import Kernel.Proofs.KeyIstScrubPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j k n : Nat} {b c b₀ : PlatformState} {o : StepObs}

theorem ScrubStore.edge (s : ScrubStore w e sig j i b c o) : Edge e sig i b c o := by
  obtain ⟨_,_,svc⟩ := s.actual
  exact svc.exactStep

theorem ScrubStore.zero (s : ScrubStore w e sig j i b c o) {p : Addr}
    (lo : 0x1208fd8 + 8*j ≤ p.toNat) (hi : p.toNat < 0x1208fd8 + 8*(j+1)) :
    peek c.cpu.external p = some 0 := by
  let u := p.toNat - (0x1208fd8 + 8*j)
  have hu : u < 8 := by unfold u; omega
  have eq : scrubAddr j + bump u = p := by
    unfold scrubAddr
    rw [bump_add,show 0x1208fd8 + 8*j + u = p.toNat by unfold u; omega]
    simp [bump]
  have z : ∀ r : Fin 8, octet 0 r.val = 0 := by decide
  exact eq ▸ (s.word u hu).trans (congrArg some (z ⟨u,hu⟩))

structure ScrubPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (k : Nat) (c : PlatformState) : Prop where
  steps : ScrubRun w e sig i b 5 k c
  ready : Live.Ready w e c
  pc : c.cpu.RIP = 0x208c85
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  last : WordAt c.cpu.external 0x1208ff8 0

theorem scrubPlan (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x208c49) :
    Resume.PlanCost e sig (ScrubCheck w e sig) 5 i b (ScrubPost w e sig i b) := by
  refine (scrubPrefix (sig := sig) (i := i) he h pc 5 (by decide)).weaken ?_
  exact fun run => ⟨run,run.ready,run.pc,run.regs,run.flags,run.frame,run.last⟩

end Kernel.Proofs.Direct.KeyHandoff
