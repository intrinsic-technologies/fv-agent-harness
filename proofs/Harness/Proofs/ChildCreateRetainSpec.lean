import Harness.Proofs.ProcessDisclosureInputs
import Harness.Proofs.ProcessDisclosurePrefix

set_option autoImplicit false
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open JobChannel.HTTPS.Agent

def KeepsSlot (r : KernelRun) (fd j : Nat) : Prop :=
  let cpu := (r.state j).cpu
  let nr := cpu.GPR[0].toNat
  nr = 22 ∨ nr = 0 ∨ nr = 30 ∨ (nr = 5 ∧ cpu.GPR[7].toNat ≠ fd)

def SlotRetention (r : KernelRun) (k n : Nat) : Prop :=
  ∀ first row e (write : Bool), Visit r k n first → PipeCall r first → FreePair r first.issue →
    Created r first row → Visit r k n e → first.resume ≤ e.issue →
    let fd := if write then 3 else 2
    (∀ j, first.resume ≤ j → j < e.issue →
      Transport.entered Harness.Spec.Runtime.large r.state j 1 → KeepsSlot r fd j) →
    PipeEnd r e.issue 1 fd row write

def RetainedReads : Prop :=
  AtCuts SlotRetention → AtCuts Retain ∧ AtCuts PrefixReads

end Harness.Proofs.ProcessDisclosure.Capture
