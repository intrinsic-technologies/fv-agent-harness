import Harness.Proofs.ProcessServiceCallsClock
import Harness.Proofs.HighMainBootStubSpec
import Harness.Proofs.ProcessTransportActiveSetup

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer X86Proofs
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def RegularClock : Prop :=
  ∀ {r : KernelRun} {k n t i j d : Nat} {s x : Slot.CPU} {vs : List Word},
    ServiceTrace.Run r k t → k ≤ n → n ≤ t → Boundary r n s →
    Launch.Machine.Frame s i (d+6) vs → Pushed s x 0x164 (pcAt j) → ServiceStep s x →
    Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat →
    (i < 0x4c6e ∧ j < 0x4c6e ∧ i ≠ 0x90) → SafeReturn (pcAt j) → ProtectedOffset j →
    ServiceTrace.Through (Regular r k t) (fun l => ¬ AtCall r l) n t fun m =>
      n < m ∧ ∃ a b u value, Boundary r m u ∧ ClockCall s x a j ∧
        (physicalEnv r k t).syscall a b ∧ Clock.Response a b value ∧
        CertClockBack (physicalEnv r k t) s a b u j (d+6) vs value ∧ CleanLow r n m

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
