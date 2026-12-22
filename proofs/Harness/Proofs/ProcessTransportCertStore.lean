import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceHttpSetup

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 600000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open ToolsArgs (Instruction)

variable [zone : SiteScope]
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {i n : Nat} {op : Instruction σ}

structure PacketStore (s t : X86.State σ) (j : Nat) (x : Word) {n : Nat} (v : BitVec n) :
    Prop extends PutBlock s t j x v where
  cert : CertStep s t

theorem packetStore [Separate σ] (h : At s i) (next : Nat) (x : Word) (v : BitVec n)
    (w : DataWritable s x (n/8)) (lo : Launch.Machine.textEnd ≤ x.toNat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨(Operand.mem x : Operand n),v⟩])
    (off : op.off = i := by rfl) (low : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, At t next ∧ PacketStore s t next x v := by
  obtain ⟨t,pt,st⟩ := h.store (op := op) next x v w lo pin pre dst put
  exact ⟨t,pt,st,.ofStep h op pre pin low (by rw [pt.ip]; exact safe) st.next off site⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
