import Harness.Spec.Headline.Conversation
import Harness.Spec.Headline.ApiToken
import Harness.Spec.Headline.Wire
import Harness.Spec.Headline.Provider
import Harness.Spec.Tools.Observable
import Harness.Spec.Agent.BootWitness
import Kernel.Spec.Guarantees.ProcessView.Images
import Kernel.Spec.CoveredRun.Run

set_option autoImplicit false

/-- Forget the harness interface without changing the boot or its execution. -/
abbrev Harness.Spec.Runtime.Run.toKernelRun {a : Kernel.Spec.Statement.KernelArtifact}
    (r : Harness.Spec.Runtime.Run a) : Kernel.Spec.CoveredRun.Run a :=
  ⟨r.world, r.env, r.initial, r.signals, r.boot⟩

namespace Harness.Spec.Headline
open Kernel.Spec.Execution
open JobChannel.Controller (Edition)
open JobChannel.HTTPS (ProviderLog)
open JobChannel.HTTPS.Agent

variable [deployment : Deployment]

def EgressGuarantee : Prop :=
  (∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    let k := userStart r t
    let n := t - k
    FramesFromService r t ∧
    (TlsLibraryContractAt r t → AuthorizedWrites r k n) ∧
    (ServiceElf.Main.bootKey r k = none → tlsOut r k n = [] ∧ wire r t = []) ∧
    CoreRequests r k n ed ∧
    (TlsLibraryContractAt r t → WireFromTls r t)) ∧
  (∀ {ρ : Type} (coins : List ρ) (left right : ρ → KernelRun) (ed ed' : Edition) (t : Nat),
    (∀ z ∈ coins,
      PinnedRun (left z) ed ∧ PinnedRun (right z) ed' ∧
      (left z).Covered t ∧ (right z).Covered t ∧
      TlsLibraryContractAt (left z) t ∧ TlsLibraryContractAt (right z) t) →
    WirePrivacy coins left right t)

def ConfinementGuarantee : Prop :=
  (∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    let k := userStart r t
    let n := t - k
    RoleRights r t ∧ HiddenReadsConfined r t ∧ HostSecretIsolated r k n ∧
    ApiTokenAccess r k t ∧
    Kernel.Spec.CoveredRun.TokenFileIsolated r.toKernelRun t ∧
    WritesConfined r t ∧
    KernelSafeAt r t ∧
    (TlsLibraryContractAt r t → KeyScrubbed r k n)) ∧
  (∀ (r s : KernelRun) (ed : Edition), PinnedRun r ed → PinnedRun s ed →
    SameExceptLoginKey r s →
    ∀ t u, r.Covered t → s.Covered u →
      TlsLibraryContractAt r t → TlsLibraryContractAt s u →
      let k := userStart r t
      let j := userStart s u
      (ServiceElf.Main.bootKey r k).map List.length =
        (ServiceElf.Main.bootKey s j).map List.length →
      SameProviderReplies r k (t - k) s j (u - j) →
      RepliesAgree r k (t - k) s j (u - j))

def IngressGuarantee : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    let k := userStart r t
    let n := t - k
    RejectedFramesIsolated r t ∧
    (∀ server : ProviderLog, TlsLibraryContractAt r t → ProviderAuthentic r server →
      OrderedCommands r k n ed server (tlsExchanges r k n) ∧
      NoUnansweredCommands r k n server) ∧
    CommandsAccepted r k n ∧
    WorkspaceCalls r k n ∧
    ChildConfinement r k n ∧
    FilesOutsideWorkUnchanged r k n

def BootFor (ed : Edition) : Prop :=
  ∃ quietRun interruptedRun : KernelRun,
    interruptedRun = { quietRun with signals := Harness.Spec.BootWitness.witnessSignals } ∧
    PinnedRun quietRun ed ∧ PinnedRun interruptedRun ed ∧
    (∃ k > 0, quietRun.Covered k ∧ Harness.Spec.BootWitness.BootOutcome ed quietRun noSignals k) ∧
    Harness.Spec.BootWitness.Interrupted interruptedRun ∧
    ∃ j > 2, interruptedRun.Covered j ∧
      Harness.Spec.BootWitness.BootOutcome ed interruptedRun Harness.Spec.BootWitness.witnessSignals j ∧
      (interruptedRun.state j).cpu.Current_Event = .Interrupt_Event

def BootGuarantee : Prop := ∀ ed : Edition, BootFor ed

def Guarantees : Prop :=
  EgressGuarantee ∧ ConfinementGuarantee ∧ IngressGuarantee ∧ BootGuarantee

end Harness.Spec.Headline
