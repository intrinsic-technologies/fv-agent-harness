import Harness.Proofs.ProcessTransportPollResult
import Harness.Proofs.ProcessTransportSendWrites

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Push
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ]

structure Online (s t : X86.State σ) (j : Nat) (vs : List Word)
    (cfg : FilterConfig) (z z' : Socket) : Prop where
  frame : Fr t j 0 vs
  sp : stackPtr t = stackPtr s + 8
  saved : Kept s t
  writes : SendWrites s t (stackPtr s).toNat 200
  same : Poll.Preserved z z'
  access : GlobalAccess t
  route : SendRoute t cfg
  socket : SocketAt t z'
  peer : ∃ p, PeerAt t p
  online : z'.phase = .online
  reach : Reach cfg z'
  failed : (dword t 0).msb = true → memLoad t.external Global.state 32 = 4
  dead : memLoad s.external Global.state 32 = 4 → memLoad t.external Global.state 32 = 4

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Push
