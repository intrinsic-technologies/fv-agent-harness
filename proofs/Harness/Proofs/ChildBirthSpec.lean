import Harness.Proofs.ProcessDisclosureHolders

set_option autoImplicit false
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (pid)
open JobChannel.HTTPS.Agent

def ChildOrigin (r : KernelRun) (k j : Nat) (p parent : Fin 16) (i l : Nat) : Prop :=
  k ≤ i ∧ l < j ∧ Transport.entered Harness.Spec.Runtime.large r.state i parent ∧
  (r.state i).cpu.GPR[0] = 22 ∧ ProcessView.Files.Applied r.state i l ∧
  0 < (r.state l).cpu.GPR[0].toInt ∧
  (r.state l).cpu.GPR[0].toNat = (pid r.state l p).toNat ∧
  (parent = 1 ∨ 3 ≤ parent.val) ∧
  ∀ u, l ≤ u → u ≤ j →
    Transport.live ProcessView.link (r.state u) p ∧ pid r.state u p = pid r.state j p

def PhysicalOrigins (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j (p : Fin 16), k ≤ j → j ≤ k+n → 3 ≤ p.val → ProcessView.User r.state j p →
    ∃ parent i l, ChildOrigin r k j p parent i l

end Harness.Proofs.ProcessDisclosure.Capture
