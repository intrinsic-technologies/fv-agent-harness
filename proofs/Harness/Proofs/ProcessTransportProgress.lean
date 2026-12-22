import Harness.Proofs.ProcessTransportSendStable
import Harness.Proofs.ProcessTransportAttempt

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {cfg : FilterConfig}
    {i n : Nat} {vs : List Word} {h : Stamp} {bs : Bytes} {f : ByteArray}

structure TxProgress (s t : X86.State σ) (cfg : FilterConfig) : Prop extends SendStable s t where
  writes : SendWrites s t (stackPtr s).toNat 152
  route : SendRoute t cfg
  state : memLoad t.external Global.state 32 = memLoad s.external Global.state 32
  tx : memLoad t.external Global.net_stats 64 = memLoad s.external Global.net_stats 64

theorem TxProgress.start [StackModel σ] [Separate σ] (p : Fr s 0x3f4 (n+19) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg) (stamp : StampAt s h)
    (args : SendArgs s h bs) :
    ∃ t, TxFrame s t 0x6d6 n vs (JobChannel.Network.TCP.packet cfg h bs) ∧
      CertWalk s t ∧ TxProgress s t cfg := by
  obtain ⟨t,q,w,_,writes,d,rcv⟩ := encode p access route stamp args
  exact ⟨t,q,w,.ofChange d (.inr (.inr (by decide))) rcv,writes,route.keep d (by decide),
    loadBefore d Global.state 32 (by decide) (by decide),
    loadBefore d Global.net_stats 64 (by decide) (by decide)⟩

theorem TxProgress.scratch (r : TxProgress s t cfg) (q : TxFrame s t i n vs f)
    (d : Binary.Change t u ((stackPtr t).toNat-64) (stackPtr t).toNat) :
    TxProgress s u cfg := by
  have depth := q.depth
  have ceiling := (stackPtr t).isLt
  have left : txf.toNat ≤ Binary.floor := by decide
  have right : Global.rcv_nxt.toNat + 4 ≤ Binary.floor := by decide
  have below := loadBefore d Global.rcv_nxt 32 (by omega) (by omega)
  have area : SendArea ((stackPtr t).toNat-64) (stackPtr t).toNat :=
    .inr (.inr (Nat.le_trans (by decide : 0x10005f320 ≤ Binary.floor) (by omega)))
  have d' := d.expand (show txf.toNat ≤ (stackPtr t).toNat - 64 by omega) (Nat.le_refl _)
  exact ⟨r.toSendStable.join (.ofChange d area below),r.writes.join (q.stack d),
    r.route.keep d' (by decide),(loadBefore d' Global.state 32 (by decide) (by decide)).trans r.state,
    (loadBefore d' Global.net_stats 64 (by decide) (by decide)).trans r.tx⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
