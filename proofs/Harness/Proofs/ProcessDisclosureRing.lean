import Harness.Proofs.ProcessResultsSpec
import Harness.Proofs.PipePublicationSteps

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline
open Harness.Spec.Headline.ResultIO (Row pipeWord pushed writes)
open Kernel.Spec.Guarantees Kernel.Spec.Platform
open JobChannel (Bytes)
open JobChannel.Harness JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def sample (r : KernelRun) (row : Row) (t : Nat) : Pipes.Slot :=
  ⟨decide (pipeWord r row t 0 = 1),
   ⟨pipeWord r row t 12,pipeWord r row t 16,
    fun i => ramReadByte (fsRam r t) (Transport.pipeAddr ProcessView.link row.val +
      BitVec.ofNat 64 (24+i)),
    decide (pipeWord r row t 4 ≠ 0),decide (pipeWord r row t 8 ≠ 0)⟩⟩

def journal (r : KernelRun) (row : Row) (start : Nat) : Nat → Pipes.Journal
  | 0 => Pipes.empty
  | d+1 => Pipes.commit (journal r row start d)
      (sample r row (start+d)) (sample r row (start+d+1))

def popped (r : KernelRun) (row : Row) (start t : Nat) : Bytes :=
  Pipes.popped (journal r row start (t-start)) (sample r row t) (sample r row (t+1))

variable {r : KernelRun} {row : Row} {start stop t : Nat}

end Harness.Proofs.ProcessDisclosure.Capture
