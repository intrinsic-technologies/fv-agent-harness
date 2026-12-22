import Harness.Proofs.ProcessTransportStable
import Harness.Proofs.ProcessTransportStack
import Harness.Proofs.ProcessTransportSendWrites
import Harness.Proofs.ProcessTransportEthernet
import Harness.Proofs.ProcessTransportRoom

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP JobChannel.Network.Fixture Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t a : X86.State σ} {cfg : FilterConfig}
    {n : Nat} {vs : List Word} {h : Stamp} {bs : Bytes}

theorem startLink [StackModel σ] [Separate σ] (p : Fr s 0x3f4 (n+19) vs)
    (access : GlobalAccess s) (route : SendRoute s cfg) (stamp : StampAt s h)
    (args : SendArgs s h bs) :
    ∃ a t, Prepared s a (n+8) vs h bs ∧
      Ethernet a t (n+8) [] (mac cfg.nextHopMac ++ mac cfg.nicMac) ∧
      GlobalAccess t ∧ SendRoute t cfg ∧ StampAt t h ∧
      gpr t 14 = BitVec.ofNat 64 (34 + h.size bs) ∧
      SendWrites s t (stackPtr s).toNat 152 := by
  obtain ⟨a,prep⟩ := prepare (n := n+8) p args (frameLocals p access)
  have ga := access.keep prep.delta
  have high := prep.frame.bank.free.low
  have small := (stackPtr a).isLt
  have bound := prep.sp
  have ra := route.keep prep.delta (Nat.le_trans (by decide) high)
  have stampA := stamp.stack prep.delta high (Nat.le_of_lt small)
  have first := ga.source ra.next (by change NetRange (config+6) 6; decide)
  have second := ga.source ra.nic (by change NetRange config 6; decide)
  obtain ⟨t,e⟩ := ethernet (n := n+6) prep.frame (ga.writable (by decide)) first rfl second rfl
  have gap : 0x100060128 ≤ (stackPtr a).toNat-16 := by
    have : 0x100060128 + 16 ≤ Binary.floor := by decide
    omega
  have value := stampA.across e.delta (by decide)
    (Nat.le_trans (by decide) gap) (by omega)
  refine ⟨a,t,prep,e,ga.keep e.delta.toChange,ra.keep e.delta.toChange (by decide),value,?_,?_⟩
  · rw [e.length,prep.len,prep.option]
    have sum := tcpLength h bs
    rw [BitVec.ofNat_add,← sum]
    change _ + (54#64) = 34#64 + (_ + (20#64))
    rw [BitVec.add_comm (34#64),BitVec.add_assoc _ (20#64) (34#64)]
    rfl
  · have d : SendWrites s a (stackPtr s).toNat 152 :=
      .stack prep.delta (by omega) (by omega) (Nat.le_refl _)
    exact d.join (.packet e.delta (by omega) (by omega) (by decide) (by decide) gap)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
