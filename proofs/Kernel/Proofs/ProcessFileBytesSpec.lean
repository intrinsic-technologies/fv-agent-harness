import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Files

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec Kernel.Spec.Execution Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

def start (x : PlatformState) (o : Files.Description) (u : Files.Inode) : Nat :=
  let m := x.cpu.external
  if Files.flags m o &&& 0x400 = 0 then Files.offset m o else Files.size m u

def Range (x y : PlatformState) (o : Files.Description) (u : Files.Inode) (pos : Nat) : Prop :=
  let base := start x o u
  (base ≤ pos ∧ pos - base < y.cpu.GPR[0].toNat) ∨
    (Files.size x.cpu.external u ≤ pos ∧ pos < base)

structure Hit (s : TraceStates) (i t : Nat) (p : Slot) (o : Files.Description)
    (u : Files.Inode) (pos : Nat) : Prop where
  entry : Call pin s p i
  number : nr s i ∈ [1,3]
  applied : Files.Applied s i t
  positive : (s t).cpu.GPR[0].toInt > 0
  file : Files.File (s i) p (s i).cpu.GPR[7].toNat o u
  covered : Range (s i) (s t) o u pos

def Stable (s : TraceStates) (i j : Nat) (u : Files.Inode) (pos : Nat) : Prop :=
  ∀ l, i ≤ l → l ≤ j →
    Files.generation (s l).cpu.external u = Files.generation (s j).cpu.external u ∧
    pos < Files.size (s l).cpu.external u ∧
    Files.byte (s l).cpu.external u pos = Files.byte (s j).cpu.external u pos

def Visit (s : TraceStates) (i j : Nat) : Prop :=
  ∀ u, ∀ pos < Files.size (s j).cpu.external u,
    (Stable s i j u pos ∧ ∀ t p o, t ≤ j → ¬ Hit s i t p o u pos) ∨
    ∃ t p o, t < j ∧ Hit s i t p o u pos ∧
      Files.generation (s i).cpu.external u = Files.generation (s j).cpu.external u ∧
      Stable s t j u pos

def FramesAtCuts : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {i j : Nat}, Booted pin w e b → CoveredPrefix e sig b j →
    let s := traceWith e sig b
    i < j → (s i).cpu.CPL = 3 → (s j).cpu.CPL = 3 →
    (∀ l, i < l → l < j → (s l).cpu.CPL ≠ 3) → Visit s i j

end Kernel.Proofs.Direct.ProcessFileBytes
