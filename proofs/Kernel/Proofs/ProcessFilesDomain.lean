import Kernel.Proofs.ProcessPathSemantics

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessView.Files (Inode generation nameAt inode)
set_option autoImplicit false

structure Domain (m : Ram) : Prop where
  links : ProcessPath.Links m
  siblings : ProcessPath.Siblings m
  named : ∀ u : Inode, u ≠ 0 → generation m u ≠ 0 → ramReadU32 m (inode u + 28) ≠ 0 →
    ∃ name, nameAt m u name
  next : memLoad m 0x4292e0 64 ≠ 0

def DomainAtCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ {i j}, Booted pin w e b → CoveredPrefix e sig b (j+1) →
    ProcessView.Call pin s i j → Domain (s j).cpu.external

def LinksAtCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ {i j}, Booted pin w e b → CoveredPrefix e sig b (j+1) →
    ProcessView.Call pin s i j → ProcessPath.Links (s j).cpu.external

end Kernel.Proofs.Direct.ProcessFiles
