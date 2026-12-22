import Harness.Spec.Headline.Conversation
import Harness.Spec.Headline.ApiToken
import Harness.Spec.Headline.Wire
import Harness.Spec.Headline.Provider
import Harness.Spec.Tools.Observable
import Harness.Spec.Agent.BootWitness
import Kernel.Spec.Guarantees.ProcessView.Images
import Harness.Spec.Headline.Guarantees

set_option warn.sorry false

/-!
# Three questions about every covered run of each permitted installation

The operator fixes one deployment before boot. The immutable network fields
determine both the kernel filter and the service's TCP destination. The service
uses one host for TLS and HTTP. Each comparison fixes the same deployment
on both sides. A `KernelRun` starts from that kernel's boot state and includes an arbitrary
interrupt schedule. `PinnedRun` fixes the three user images. At cut `t` the machine
has taken steps strictly below `t`. The state at `t` is included, even when the next
instruction would leave the x86 model. The first user boundary is `k`, or `t` during
boot. The pipe and TLS observations span `n = t - k` steps, including any effects
of calls whose callers have yet to resume.

This is the challenge for `lake comparator --config comparator.harness.json`.
It imports only the specification. `Harness.Proofs` proves the same four theorems independently.
-/

set_option autoImplicit false

namespace Harness.Statements

open Kernel.Spec.Execution
open JobChannel.Controller (Edition)  -- A controller layout and its operator-supplied task text.
open JobChannel.HTTPS (ProviderLog)
open JobChannel.HTTPS.Agent
open Harness.Spec.Headline

/-- Where can the agent send data, and what can it send? -/
theorem pinnedEgressGuarantee :
  ∀ (deployment : Harness.Spec.Deployment), deployment.Permitted →
    letI := deployment
    (∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
      let k := userStart r t
      let n := t - k
      -- “Every outgoing Ethernet frame is TCP to the compiled address and port, and is sent on
      -- behalf of service. No other program causes a frame.”
      FramesFromService r t ∧
      -- “At every moment, the bytes service has handed to the TLS library for sending are the
      -- beginning of one fixed stream: HTTP requests to the provider, each with the API token as bearer
      -- token and a body that service builds by a fixed rule from the request core produced and the
      -- provider’s earlier replies. Nothing else is handed over. If no API token was given at boot,
      -- nothing is sent.”
      (TlsLibraryContractAt r t → AuthorizedWrites r k n) ∧
      (ServiceElf.Main.bootKey r k = none → tlsOut r k n = [] ∧ wire r t = []) ∧
      -- “The requests core produces are exactly the ones the task, the earlier replies and the
      -- local tool results determine, with at most 32 MiB of request traffic.”
      CoreRequests r k n ed ∧
      -- “The data in every outgoing frame is bytes that the TLS library produced, and nothing else.”
      (TlsLibraryContractAt r t → WireFromTls r t)) ∧
    -- “Take two runs with different conversations (different prompts, replies and tool results) in
    -- which the network behaves the same. The observer sees every frame that leaves the machine, in
    -- order, but not the time between frames. The observer’s advantage in telling the two runs apart is
    -- at most the sum of two terms: how well it tells TLS output from simulated output, and how often
    -- the traffic patterns differ. This statement gives no bound on either term. The pattern is
    -- everything about the outgoing frames except their data: how many there are, their order and
    -- sizes, and their headers (addresses, sequence numbers, acknowledgements and options). When the
    -- two runs have the same traffic pattern, only the TLS term is left. Equal message counts and
    -- sizes are not enough for this on their own: how long the programs take can depend on the
    -- conversation, and that can show as an extra acknowledgement or resend.”
    (∀ {ρ : Type} (coins : List ρ) (left right : ρ → KernelRun) (ed ed' : Edition) (t : Nat),
      (∀ z ∈ coins,
        PinnedRun (left z) ed ∧ PinnedRun (right z) ed' ∧
        (left z).Covered t ∧ (right z).Covered t ∧
        TlsLibraryContractAt (left z) t ∧ TlsLibraryContractAt (right z) t) →
      WirePrivacy coins left right t) := by sorry

/-- Can a program escape its role or steal secrets? -/
theorem pinnedConfinementGuarantee :
  ∀ (deployment : Harness.Spec.Deployment), deployment.Permitted →
    letI := deployment
    (∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
      let k := userStart r t
      let n := t - k
      -- “Only service can use the network. Only tools and its children have general file
      -- access. Each pipe endpoint is held only by its owner. No descriptor can read
      -- /secret/api_token. Only service can use the dedicated token read. Its API token
      -- comes from that file and it rejects a startup page containing a credential.”
      RoleRights r t ∧ HiddenReadsConfined r t ∧ HostSecretIsolated r k n ∧
      ApiTokenAccess r k t ∧
      -- “Unless the kernel is running in the service address space, changing only the
      -- token file bytes preserves the entire step observation and all other state.”
      Kernel.Spec.CoveredRun.TokenFileIsolated r.toKernelRun t ∧
      -- “An instruction of one program writes no memory outside that program’s own. When it traps
      -- or is interrupted, the processor saves its state in the kernel’s fixed save area and nowhere
      -- else. The network card writes only into its own memory.”
      WritesConfined r t ∧
      -- “Kernel code is never modified, interrupts stay masked in the kernel, and all of this holds
      -- even under an endless flood of non-maskable interrupts.”
      KernelSafeAt r t ∧
      -- “Inside service the API token lives in one private record. Service wipes the startup page and
      -- its tracked temporary buffers before it uses a pipe, and wipes the record when it exits.”
      (TlsLibraryContractAt r t → KeyScrubbed r k n)) ∧
    -- “Take two runs that differ only in the API token, with tokens of equal length, in which the
    -- provider gives the same replies. Then the bytes service writes to core are the same in both,
    -- the first byte, the second, and so on, up to the first difference, if there is one. At that
    -- point one run sends the fixed “unavailable” error of service where the other sends the reply.
    -- This can happen in only two ways. The time check in service fails in one run and passes in the
    -- other. Or the two requests differ in length, and only the shorter one leaves enough room in the
    -- saved conversation to keep the same provider reply. Nothing is claimed about the two runs
    -- after that first difference.”
    (∀ (r s : KernelRun) (ed : Edition), PinnedRun r ed → PinnedRun s ed →
      SameExceptLoginKey r s →
      ∀ t u, r.Covered t → s.Covered u →
        TlsLibraryContractAt r t → TlsLibraryContractAt s u →
        let k := userStart r t
        let j := userStart s u
        (ServiceElf.Main.bootKey r k).map List.length =
          (ServiceElf.Main.bootKey s j).map List.length →
        SameProviderReplies r k (t - k) s j (u - j) →
        RepliesAgree r k (t - k) s j (u - j)) := by sorry

/-- What can an outsider change? -/
theorem pinnedIngressGuarantee :
  ∀ (deployment : Harness.Spec.Deployment), deployment.Permitted →
    letI := deployment
    ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
      let k := userStart r t
      let n := t - k
      -- “Swapping one rejected frame for another of the same length, handled the same way by the
      -- network card, leaves every program’s memory, the outgoing traffic and the accepted data
      -- unchanged.”
      RejectedFramesIsolated r t ∧
      (∀ server : ProviderLog, TlsLibraryContractAt r t → ProviderAuthentic r server →
        -- “Every command tools receives was asked for in a reply that the provider gave to a
        -- request of this conversation. Commands arrive in the order they were asked for, each at most
        -- once.”
        OrderedCommands r k n ed server (tlsExchanges r k n) ∧
        -- “If the provider gave no reply, no command reaches tools.”
        NoUnansweredCommands r k n server) ∧
      -- “tools runs a command only if it is one of the seven specified ones with well-formed
      -- arguments.”
      CommandsAccepted r k n ∧
      -- “At startup tools installs a fixed set of files. After that, every file call tools itself
      -- makes is the one a short workspace model assigns to the command it is running. Its paths stay
      -- inside /work and it never makes a network call.”
      WorkspaceCalls r k n ∧
      -- “A command can start a program, such as a C program the agent wrote. That program may try any
      -- path. It still cannot read the contents of /secret/api_token, cannot use the network, and cannot
      -- change a file outside /work.”
      ChildConfinement r k n ∧
      -- “Files outside /work are as they were when the first program started, whatever tools and the
      -- programs it starts do.”
      FilesOutsideWorkUnchanged r k n := by sorry

/-! ### Non-vacuity witness for concrete boots -/

/-- For every permitted deployment and task, two boots reach user mode with that kernel,
service, task-specific controller and the fixed tools image. They start from the same machine with
the same inputs and differ only in the interrupts.

* The quiet boot has no interrupts. It reaches user mode at some step `k > 0`, with all startup
  tables in place, serial output written, and the controller reaching its first `write(1, header, 5)`
  syscall when run alone from the step-`k` RAM (`BootOutcome`).
* The interrupted boot takes an NMI at step 0 and receives a masked external interrupt `0x31` at
  step 2 (`Interrupted`). It still reaches user mode at some step `j > 2` with the external
  interrupt still pending and `BootOutcome` satisfied.

The two runs instantiate the pinned-image and coverage hypotheses through
first user entry. `TlsLibraryContractAt` holds trivially on boots without an API token,
and also holds vacuously on these boots with a token through first user entry (`k` / `j`).
Neither witness exhibits a completed handshake. -/
theorem pinnedBootWitness :
  ∀ (deployment : Harness.Spec.Deployment), deployment.Permitted →
    letI := deployment
    ∀ ed : Edition, ∃ quietRun interruptedRun : KernelRun,
      interruptedRun = { quietRun with signals := Harness.Spec.BootWitness.witnessSignals } ∧
      PinnedRun quietRun ed ∧ PinnedRun interruptedRun ed ∧
      (∃ k > 0, quietRun.Covered k ∧ Harness.Spec.BootWitness.BootOutcome ed quietRun noSignals k) ∧
      Harness.Spec.BootWitness.Interrupted interruptedRun ∧
      ∃ j > 2, interruptedRun.Covered j ∧
        Harness.Spec.BootWitness.BootOutcome ed interruptedRun Harness.Spec.BootWitness.witnessSignals j ∧
        (interruptedRun.state j).cpu.Current_Event = .Interrupt_Event := by sorry

end Harness.Statements
