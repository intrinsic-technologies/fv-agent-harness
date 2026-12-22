import Kernel.Proofs.ProcessFilesRows
import Kernel.Proofs.AssemblyLiveReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open ProcessView.Files (File mode size offset generation)
open Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false

def FileAtCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ {i j o u}, Booted pin w e b → CoveredPrefix e sig b (j+1) →
    ProcessView.Call pin s i j → File (s j) i (s j).cpu.GPR[7].toNat o u →
    let m := (s j).cpu.external
    (ofKind m o.val = 1 → mode m u &&& 0o170000 = 0o100000 ∧ offset m o < 2^63) ∧
    (ofKind m o.val = 2 → mode m u &&& 0o170000 = 0o40000)

def DirectorySizeAtCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ {i j}, Booted pin w e b → CoveredPrefix e sig b (j+1) →
    ProcessView.Call pin s i j →
    let m := (s j).cpu.external
    ∀ u, (u = 0 ∨ generation m u ≠ 0) → mode m u &&& 0o170000 = 0o40000 → size m u = 0

def RegularObjectAtUser (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ {j}, Booted pin w e b → CoveredPrefix e sig b j → (s j).cpu.CPL = 3 →
    let m := (s j).cpu.external
    ∀ k : Fin 128, ofKind m k.val = 1 → 4 ≤ (ofObj m k.val).toNat

def RegularObjectAtEntry : Prop :=
  ∀ {w e sig b j i}, PhysicalEntry LiveQueueVisits w e sig b j i →
    let m := (Checked.Execution.traceWith e sig b j).cpu.external
    ∀ k : Fin 128, ofKind m k.val = 1 → 4 ≤ (ofObj m k.val).toNat

end Kernel.Proofs.Direct.ProcessFiles
