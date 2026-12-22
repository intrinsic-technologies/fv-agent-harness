import Kernel.Proofs.PrepPlanProgress
import Kernel.Proofs.PrepPlanQuiet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPlan
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

universe u

structure Rules (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (cpu : X86.State Ram) {A : Type u} (I : Invariant A) (rank : Rank A) : Prop
    extends Progress e h I rank where
  start : ∃ a, I true a (initial cpu)
  safe : ∀ {q a s}, I q a s → Safe w l cpu.external s
  finish : ∀ {q a s}, I q a s → terminal s = true → Outcome w e l h cpu.external s
  reject : ∀ {a s}, I true a s → s.cpu.RIP = KernelLinkMap.pinned.faultHaltPc → ¬ h.Supported

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}
variable {cpu : X86.State Ram} {A : Type u} {I : Invariant A} {rank : Rank A}

namespace Rules

end Rules

end Kernel.Proofs.Direct.PrepPlan
