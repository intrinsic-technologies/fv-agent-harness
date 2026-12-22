import Harness.Proofs.ProcessToolsCommandCuts
import Harness.Proofs.ProcessToolsTemplate
import Harness.Proofs.ProcessResultsAssembly
import Harness.Proofs.ProcessResultsCommand

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Harness.Spec.Runtime Harness.Spec.Headline ToolsShared
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView (Call)
open ProcessResults (Caller Entry Output Past)

structure InvokeSaved (main origin : CPU) : Prop where
  argv : ArgvWords origin.external
  ret : memLoad origin.external 0x103feffb8 64 = pcAt 0x13
  caller : Caller main origin
  sp : stackPtr origin = 0x103fefeb0
  args : memLoad origin.external 0x103feff50 64 = gpr main 12

def InvokeAt (r : KernelRun) (k n i j u : Nat) (f : Frame) (main : CPU) : Prop :=
  (CommandVisit r k u ∧ Past r k u i f [] ∧
    ∀ h, j ≤ h → h ≤ u → h < k+n → ¬ Call large r.state 1 h) ∨
  ∃ l t, j ≤ l ∧ l ≤ u ∧ (∀ h, j ≤ h → h < l → ¬ Call large r.state 1 h) ∧
    Past r k l i f [] ∧ Active r l 1 t ∧
    ((∃ a, Entry t f a ∧ ToolIO.Accepted r k l i f a ∧ InvokeSaved main t) ∨
      (Tools.prepare f = none ∧ ∃ origin result, Output origin t result ∧ InvokeSaved main origin))

end JobChannel.HTTPS.Agent.ProcessTools.Main
