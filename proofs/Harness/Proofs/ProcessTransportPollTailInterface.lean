import Harness.Proofs.ProcessTransportPollPoint
import Harness.Proofs.ProcessTransportPollInterface

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ]

structure Failed (root s : X86.State σ) (cfg : FilterConfig) (z₀ z : Socket)
    (n : Nat) (vs : List Word) : Prop where
  here : Here root s 0xb1b n vs
  writes : Writes root s (stackPtr root).toNat 280
  same : Preserved z₀ z
  access : GlobalAccess s
  route : SendRoute s cfg
  reach : Reach cfg z
  phase : z.phase = .sentSyn ∨ z.phase = .online
  online : z₀.phase = .online → z.phase = .online
  sender : z.phase = .online → SocketAt s z ∧ ∃ p, PeerAt s p
  dead : Dead s

end

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Platform
open _root_.Harness.Spec.Headline (WireFromTls)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def TailCall (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : Prop :=
  ∀ {n d j : Nat} {root s : Slot.CPU} {vs : List CoreTransfer.Word} {z₀ z : Socket},
    Linked r k n t cfg z s →
    Launch.Machine.Frame root 0x75d (d+35) (pcAt j :: vs) →
    (Point root s cfg z₀ z 0xab9 (d+26) (pcAt j :: vs) ∨
      Failed root s cfg z₀ z (d+26) (pcAt j :: vs)) →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) →
    WireFromTls r t ∨ ∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
      (z₀.phase = .online → Online root u j vs cfg z₀ z') ∧
      (z₀.phase = .sentSyn → j = 0x3b1 → Opening root u vs cfg z₀ z') ∧
      InsideBio r (k+n) (k+m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
