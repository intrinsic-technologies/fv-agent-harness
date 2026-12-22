import Harness.Proofs.ProcessTransportConnectJournalSent

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {start : Nat}

section
variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket} {s : Slot.CPU}

theorem JournalLinked.pollingLoop (h : JournalLinked start r k n t cfg z s)
    {go : Slot.CPU → Socket → Prop} {stop : Nat → Slot.CPU → Socket → Prop} (initial : go s z)
    (body : ∀ {i a x}, JournalLinked start r k i t cfg x a → go a x →
      JournalCut r start t ∨ (∃ j b y, i < j ∧ JournalLinked start r k j t cfg y b ∧
        NoSend r (k+i) (k+j) ∧ Poll.Preserved x y ∧ (stop j b y ∨ go b y))) :
    JournalCut r start t ∨ (∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ Poll.Preserved z z' ∧ stop m u z') := by
  generalize eq : t - (k+n) = fuel
  induction fuel using Nat.strongRecOn generalizing n s z with
  | ind fuel ih =>
    rcases body h initial with done|⟨l,v,y,lt,link,q,same,last|next⟩
    · exact .inl done
    · exact .inr ⟨l,v,y,lt,link,q,same,last⟩
    have smaller : t - (k+l) < fuel := by have := link.bound; omega
    rcases ih _ smaller link next rfl with done|⟨m,u,z',hi,out,post,preserved,final⟩
    · exact .inl done
    exact .inr ⟨m,u,z',by omega,out,q.join post,same.trans preserved,final⟩

end

end JobChannel.HTTPS.Agent.ServiceElf.Transport
