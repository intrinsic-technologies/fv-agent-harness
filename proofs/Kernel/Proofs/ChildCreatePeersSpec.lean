import Kernel.Proofs.ChildCreateOutcomeSpec
import Kernel.Proofs.ProcessSwitchReady

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (AnswerReady)
open Assembly.Slice (UserResources)
open ProcessSwitch (Waiting AnswerReturns)

structure Exclusive (x : PlatformState) (q : Fin 16) : Prop where
  live : field x.cpu.external q 0 = 1
  head : field x.cpu.external q 12 = 0
  count : field x.cpu.external q 16 = 0
  reader : Binding x 1 2 q false
  writer : Binding x 1 3 q true
  only : ∀ p fd wr, Binding x p fd q wr → p = 1 ∧ fd = (if wr then 3 else 2)

def PreservedTables (x y : PlatformState) : Prop :=
  (Available x.cpu.external → Available y.cpu.external) ∧
  ∀ q, Exclusive x q → Exclusive y q

def PeerTables : Prop :=
  ∀ {w e sig b j ip result t x m l},
    Waiting w e sig b j 1 ip result 1 t x →
    AnswerReady w e sig b (UserResources w) 1 result m x →
    j < m → m ≤ l → Kernel.Spec.Execution.CoveredPrefix e sig b l →
    ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) 1 j l →
    PreservedTables x (traceWith e sig b l)

end Kernel.Proofs.Direct.ChildCreate
