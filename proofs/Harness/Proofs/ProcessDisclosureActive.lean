import Harness.Proofs.ProcessDisclosureStart
import Harness.Proofs.ProcessToolsIssue
import Kernel.Proofs.ProcessSwitchBirthClear

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView (User Next Away)
open Kernel.Proofs.Direct.ProcessSwitch (FetchClear)
open JobChannel.Startup JobChannel.CoreTransfer JobChannel.Gate
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open Harness.Spec.Runtime
open ToolsShared
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n a i birth : Nat} {q : Fin 16} {s : CPU}

theorem activeSteps (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (follow : Follows r k n q) :
    ChildSteps r k n q (fun a => Active r a q) := by
  refine ⟨fun _ _ h => h.user,fun _ _ h => ⟨h.rax,(h.equal.regs.gpr 7).symm⟩,follow,?_⟩
  intro l m lower upper next u here ip code miss
  have hi := Nat.lt_of_lt_of_le next.order upper
  rcases here.issue kernel cov pv lower hi code (by decide : 0x20a3 ∈ syscallSites) ip with
    stutter | issued
  · exact stutter.2 m upper next
  exact (miss issued.call).elim

theorem activateReturn (now : User r.state a q) (maps : Mappings (r.state a) q)
    (here : At r a q s) (start : ForkReturn s)
    (regs : ProcessView.Registers r.state i a) (fetch : FetchClear (r.state a)) :
    Active r a q (withVectors s r a) ∧ ForkReturn (withVectors s r a) := by
  have zero : ToolsTrace.needed s.RIP = 0 := by rw [start.ip]; kernel_rfl
  have sample := sample_of_resume here now maps start.ready zero
  refine ⟨⟨sample,returned_clear regs fetch⟩,?_⟩
  apply start.replace sample.ready <;> simp only [withVectors]

def FirstClear (r : KernelRun) (k n : Nat) : Prop :=
  ∀ q i birth a, k ≤ i → ProcessView.Files.Applied r.state i birth →
    User r.state i 1 → birth < a → a ≤ k+n → User r.state a q → Away r.state q birth a →
      FetchClear (r.state a)

theorem firstClear (cov : r.Covered (k+n)) : FirstClear r k n := by
  have boot : Booted Kernel.Proofs.Direct.pin r.world r.env r.initial := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact r.boot
  intro q i birth a _ ap user lt hi now away
  exact Kernel.Proofs.Direct.ProcessSwitch.birthClear boot (cov.mono hi) user now
    ap.order (ap.kernel birth ap.order (Nat.le_refl _)) lt away

end Harness.Proofs.ProcessDisclosure.Capture
