import Harness.Proofs.ProcessResultPumpPartial
import Harness.Proofs.ProcessResultWaitSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

def PartialWait (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live stop es j s t} {child : Int} {out : Bytes},
    PumpSession r k n i f a live stop → Entry s f a → live es j t → Parent a s t 0x1d10 →
    0 < child → (gpr t 14).toInt = child → out.length ≤ ResultIO.captureLimit →
    (gpr t 3).toNat = out.length → Resident t.external 0x100042350 out →
    stop ∨ ∃ (retries : List ResultIO.Event) (w : ResultIO.Event) (u : CPU),
      j ≤ w.resume ∧ live (es ++ retries ++ [w]) w.resume u ∧ Parent a s u 0x1d2f ∧
      (∀ e ∈ retries, ResultIO.Wait r child.toNat e ∧ e.code r = -11 ∧ e.buf r ≠ 0) ∧
      ResultIO.Wait r child.toNat w ∧ w.code r ≠ -11 ∧ w.buf r ≠ 0 ∧
      (gpr u 0).toInt = w.code r ∧ (gpr u 14).toInt = child ∧
      w.buf r = (gpr u 5 + (-128#64)).toNat ∧
      (gpr u 3).toNat = out.length ∧ Resident u.external 0x100042350 out

end JobChannel.HTTPS.Agent.ProcessResults.Run
