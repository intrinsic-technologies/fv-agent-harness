import Harness.Proofs.ProcessWorkPathsSpec

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline Harness.Spec.Runtime JobChannel.HTTPS.Agent JobChannel.Harness
open Kernel.Spec.Guarantees Kernel.Proofs.Direct.ProcessFiles
open Kernel.Spec.Guarantees.ProcessView (BytesAt Call)

def CompilerPath (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {p : Fin 16} {j}, k ≤ j → j < k+n → Call large r.state p j →
    BytesAt (r.state j) p 0x10000317f (literal "/work/bin/tinycc" ++ [0]) →
    ToolIO.WorkPath (r.state j) p 0x10000317f Workspace.compiler

def CompilerPathAtCalls : Prop :=
  ∀ {r : KernelRun} {k n : Nat}, r.Covered (k+n) → FirstUser r.state k →
    (∀ m ≤ n, Update (fsRam r k) (fsRam r (k+m))) → CompilerPath r k n

end Harness.Proofs.ProcessWorkspace
