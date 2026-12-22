import Kernel.Proofs.ChildCreatePeersSpec
import Kernel.Proofs.ChildCreateCell

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open RunGuardCold (AnswerReady)
open Assembly.Slice (UserResources)
open ProcessView (User)
open FsRun (number fileKind object)

structure WorkerFields (x y : PlatformState) : Prop where
  index : ∀ f, number y.cpu.external 1 f = number x.cpu.external 1 f
  fields : ∀ (f : Fin 32) (o : Fin 128), number x.cpu.external 1 f = o.val + 1 →
    fileKind y.cpu.external (o.val + 1) = fileKind x.cpu.external (o.val + 1) ∧
    object y.cpu.external (o.val + 1) = object x.cpu.external (o.val + 1)

def FirstWorker : Prop :=
  ∀ {w e sig b result m x l},
    AnswerReady w e sig b (UserResources w) 1 result m x →
    m ≤ l → CoveredPrefix e sig b l → User (traceWith e sig b) l 1 →
    ∃ u, m ≤ u ∧ u ≤ l ∧ (traceWith e sig b u).cpu.CPL = 3 ∧
      WorkerFields x (traceWith e sig b u) ∧
      (∀ row, Exclusive x row → Exclusive (traceWith e sig b u) row)

def SavedWorker : Prop :=
  ∀ {w e sig b result m x l},
    AnswerReady w e sig b (UserResources w) 1 result m x →
    m ≤ l → CoveredPrefix e sig b l → User (traceWith e sig b) l 1 →
    (∀ h, m ≤ h → h < l → ¬ User (traceWith e sig b) h 1) →
    WorkerFields x (traceWith e sig b l)

def CloseOther : Prop :=
  ∀ {w e sig b j l}, Booted pin w e b → CoveredPrefix e sig b l →
    let s := traceWith e sig b
    ProcessView.Call pin s 1 j → ProcessView.nr s j = 5 → j < l →
    ProcessView.Away s 1 j l → User s l 1 →
    ∀ (f : Fin 32) row write, f.val ≠ (s j).cpu.GPR[7].toNat →
    Binding (s j) 1 f.val row write → Binding (s l) 1 f.val row write

end Kernel.Proofs.Direct.ChildCreate
