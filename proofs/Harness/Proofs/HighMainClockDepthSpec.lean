import Harness.Proofs.HighMainBootTypedSpec
import Harness.Proofs.ProcessScrubDepthWalk

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.BootTime
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu Secure

variable [zone : SiteScope] {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

abbrev TypedEntryDepth (s t : X86.State σ) (j : Nat) : Prop :=
  ∃ a, ClockCall s t a j ∧ ProtectedWalk t a ∧ StableWalk (stackPtr s).toNat t a ∧
    DepthWalk (stackPtr s).toNat t a

abbrev TypedCallDepth (s t : X86.State σ) (j : Nat) : Prop :=
  ∃ a, CertClockCall s t a j ∧ ProtectedWalk s a ∧ StableWalk (stackPtr s).toNat s a ∧
    DepthWalk (stackPtr s).toNat s a

abbrev TypedBackDepth (env : Environment σ) (s a b : X86.State σ)
    (j n : Nat) (vs : List Word) (value : Clock.Reading) : Prop :=
  ∃ u, CertClockBack env s a b u j n vs value ∧ ProtectedWalk b u ∧
    StableWalk (stackPtr s).toNat b u ∧
    DepthWalk (stackPtr s).toNat b u

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.BootTime
