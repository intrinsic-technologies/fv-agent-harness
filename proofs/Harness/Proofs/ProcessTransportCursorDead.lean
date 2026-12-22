import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.ProcessTransportCursorPreserve
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.CoreTransfer JobChannel.Network.TCP JobChannel.Broker.Linked
open _root_.Harness.Proofs.Headline.Transport

variable {σ : Type} [PhysicalMemory σ] {s t u : X86.State σ} {z : Socket}

abbrev Dead (s : X86.State σ) := memLoad s.external Global.state 32 = 4

theorem Dead.preserve (h : Dead s) (same : SameTransport s t) : Dead t :=
  (same.load Global.state 32 (by decide)).trans h

theorem SocketAt.observed (socket : SocketAt s z) (bs : Bytes) :
    SocketAt s (offer z bs) :=
  ⟨socket.tx,socket.state,socket.port,socket.iss,socket.syn,
    fun online => (socket.queue online).offer bs⟩

variable [Bindings] [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {lo hi : Nat}

theorem Dead.keep (h : Dead s) (d : Binary.Change s t lo hi)
    (off : Global.state.toNat+4 ≤ lo ∨ hi ≤ Global.state.toNat) : Dead t :=
  (loadAcross (x := Global.state) (bits := 32) d (by decide) off).trans h

theorem Dead.sender (h : Dead s) (d : Binary.Change s t lo hi) (off : OutsideSender lo hi) :
    Dead t :=
  h.keep d off.2.2.2.1

end JobChannel.HTTPS.Agent.ServiceElf.Transport
