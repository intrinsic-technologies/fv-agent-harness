import Harness.Proofs.ProcessTransportPayloadCopy
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {x : Word} {n : Nat}
    {h : Stamp} {bs : Bytes}

theorem GlobalAccess.writable (g : GlobalAccess s) (bounds : NetRange x n) :
    WritableRange s x n := by
  have start : endText ≤ 0x10002e000 := by decide
  exact ⟨Nat.le_trans start bounds.1,Nat.le_trans bounds.2 (by decide),
    fun _ lt => g.write (bounds.part (by omega))⟩

theorem GlobalAccess.source (g : GlobalAccess s) (data : Resident s.external x bs)
    (bounds : NetRange x bs.length) : ByteSource s x bs :=
  ⟨fun _ lt => g.read (bounds.part (by omega)),data⟩

theorem bodyRoom (g : GlobalAccess s) (fit : h.size bs ≤ 1480) :
    WritableRange s (bodyPtr h) bs.length := by
  apply g.writable
  unfold NetRange
  rw [bodyPtr_eq]
  have low : 0x10002e000 ≤ txf.toNat := by decide
  have high : txf.toNat + 1514 ≤ 0x100060128 := by decide
  unfold Stamp.size at fit
  constructor <;> omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport
