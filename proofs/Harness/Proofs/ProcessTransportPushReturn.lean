import Harness.Proofs.ProcessTransportPushCall
import Harness.Proofs.ProcessTransportPushExit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {root s a b t : X86.State σ} {n : Nat} {vs : List Word}
    {cfg : FilterConfig} {ok : Bool}

theorem PushCall.resume (c : PushCall s a n (pushSlots root vs))
    (q : PushFrame root s 0xd70 n vs) (ans : SendResult a b 0xd75 (pushSlots root vs) cfg ok) :
    ∃ t, CertPath b t (if ok then 0xd79 else 0xdcc) ∧
      PushFrame root t (if ok then 0xd79 else 0xdcc) n vs ∧
      SendWrites s t (stackPtr root).toNat 200 ∧ Kept s t := by
  have depth := c.sp
  have sp : stackPtr b = stackPtr s := by
    rw [ans.sp]
    apply BitVec.eq_of_toNat_eq
    have := (stackPtr s).isLt
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have front := q.sp
  have stack : SendWrites s a (stackPtr root).toNat 200 :=
    .stack c.delta (Nat.le_trans (by decide) c.low) (by omega) (by omega)
  have delta : Binary.Change s b 0x10002e000 (stackPtr s).toNat :=
    (c.delta.expand (Nat.le_trans (by decide) c.low) (Nat.le_refl _)).then
      (ans.writes.toChange.expand (Nat.le_refl _) (by omega))
  have atB : At b 0xd75 := ⟨ans.frame.mapped,ans.frame.ready,ans.frame.wide,ans.frame.rip⟩
  obtain ⟨t,pt,gt⟩ := pushTest (ok := ok) atB ans.status
  have saved : Kept s t := by
    intro j hj
    have free : ∀ i ∈ preserved, i ∉ ([4] : List Reg) := by decide
    rw [gt,ans.saved j hj,c.saved j (free j hj)]
  have st : stackPtr t = stackPtr s := (show stackPtr t = stackPtr b from congrFun gt 4).trans sp
  refine ⟨t,pt,⟨⟨pt.mapped,pt.wide,pt.ready,pt.ip,
      q.frame.bank.next st (delta.then (.still pt.mem)) (Nat.le_refl _)⟩,
    by rw [st]; exact front,(saved 13 (by decide)).trans q.keep,(saved 3 (by decide)).trans q.zero⟩,
    (stack.join (ans.writes.expand (by omega) (by omega))).join (.still pt.mem),saved⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
