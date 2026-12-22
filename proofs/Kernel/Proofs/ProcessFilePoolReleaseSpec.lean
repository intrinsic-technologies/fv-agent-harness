import Kernel.Proofs.ProcessFilePoolVisitsSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open ProcessView.Files (File Inode generation)
set_option autoImplicit false

def Present (x : PlatformState) (u : Inode) : Prop :=
  u = 0 ∨ generation x.cpu.external u ≠ 0

def Occupied (x : PlatformState) : Prop :=
  ∀ {fd o u}, File x 1 fd o u → Present x u

def OccupiedAtUser : Prop :=
  ∀ {w e sig b j}, Booted pin w e b → CoveredPrefix e sig b j →
    (traceWith e sig b j).cpu.CPL = 3 → Occupied (traceWith e sig b j)

def Descriptions (s : TraceStates) (i j : Nat) : Prop :=
  ∀ {fd o u}, File (s i) 1 fd o u → ∀ l, i ≤ l → l ≤ j → File (s l) 1 fd o u

def Generations (s : TraceStates) (i j : Nat) : Prop :=
  ∀ u, Present (s j) u → ∀ l, i ≤ l → l ≤ j →
    generation (s l).cpu.external u = generation (s i).cpu.external u

def Surviving (s : TraceStates) (i j : Nat) : Prop :=
  (∀ r, i ≤ r → r ≤ j → Transport.live ProcessView.link (s r) 1) →
    ∀ {fd o u}, File (s i) 1 fd o u →
      (∀ l, i ≤ l → l ≤ j → File (s l) 1 fd o u) ∧
      (Present (s j) u → Holds s i j fd o u)

end Kernel.Proofs.Direct.ProcessFilePool
