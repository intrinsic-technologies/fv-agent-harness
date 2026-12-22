import Kernel.Proofs.ProcessFileBytesPreserve
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false

structure Adjacent (s : TraceStates) (i j : Nat) : Prop where
  order : i < j
  later : (s j).cpu.CPL = 3
  quiet : ∀ k, i < k → k < j → (s k).cpu.CPL ≠ 3

def Preserves (s : TraceStates) (i j : Nat) : Prop :=
  RamfsInv FsRun.poolWords (s i).cpu.external →
    RamfsInv FsRun.poolWords (s j).cpu.external ∧ Backward s i j

def NonWriteRow (accept : Nat → Prop) : Prop :=
  ∀ {w e sig b i p n ip j}, PhysicalEntry LiveQueueVisits w e sig b i p →
    IssuedCall w e sig b i p n ip → accept (nr (traceWith e sig b) i) →
    CoveredPrefix e sig b j → Adjacent (traceWith e sig b) i j →
    Backward (traceWith e sig b) (i+1) j

def WriteRow (num : Nat) : Prop :=
  ∀ {w e sig b i p n ip j}, PhysicalEntry LiveQueueVisits w e sig b i p →
    IssuedCall w e sig b i p n ip → nr (traceWith e sig b) i = num →
    CoveredPrefix e sig b j → Adjacent (traceWith e sig b) i j →
    Visit (traceWith e sig b) i j

def TrapRow : Prop :=
  ∀ {w e sig b i p j}, PhysicalEntry LiveQueueVisits w e sig b i p →
    UserRun.AtTrap w sig (i+1) p (traceWith e sig b (i+1)) →
    CoveredPrefix e sig b j → Adjacent (traceWith e sig b) i j →
    Backward (traceWith e sig b) (i+1) j

end Kernel.Proofs.Direct.ProcessFileBytes
