import Kernel.Proofs.ChildCreateWorkerSpec
import Kernel.Proofs.ProcessSwitchFault

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessSwitch (Approach)
open FsRun (number fileKind object)
open SlotModel.Schedule (stateWord)

structure SlotFrame (x y : PlatformState) (p : Fin 16) : Prop where
  index : ∀ f, number y.cpu.external p f = number x.cpu.external p f
  fields : ∀ (f : Fin 32) (o : Fin 128), number x.cpu.external p f = o.val + 1 →
    fileKind y.cpu.external (o.val + 1) = fileKind x.cpu.external (o.val + 1) ∧
    object y.cpu.external (o.val + 1) = object x.cpu.external (o.val + 1)
  binding : ∀ fd row write, Binding y p fd row write ↔ Binding x p fd row write

def ApproachFrame : Prop :=
  ∀ {w e sig b m x l}, Approach w e sig b m x →
    ∀ p, stateWord x.cpu.external p = 1 →
    let s := traceWith e sig b
    m ≤ l → CoveredPrefix e sig b l → (s l).cpu.CPL = 3 →
    (∀ t, m ≤ t → t < l → (s t).cpu.CPL ≠ 3) →
    (∀ t, m ≤ t → t ≤ l → Transport.live ProcessView.link (s t) p) → SlotFrame x (s l) p

def ApproachExclusive : Prop :=
  ∀ {w e sig b m x l}, Approach w e sig b m x →
    stateWord x.cpu.external 1 = 1 →
    let s := traceWith e sig b
    m ≤ l → CoveredPrefix e sig b l → (s l).cpu.CPL = 3 →
    (∀ t, m ≤ t → t < l → (s t).cpu.CPL ≠ 3) →
    (∀ t, m ≤ t → t ≤ l → Transport.live ProcessView.link (s t) 1) →
    ∀ row, Exclusive x row → Exclusive (s l) row

end Kernel.Proofs.Direct.ChildCreate
