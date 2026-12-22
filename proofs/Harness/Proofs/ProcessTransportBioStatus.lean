import Harness.Proofs.ProcessTransportBioOffer
import Harness.Proofs.ProcessTransportBioReturn
import Harness.Proofs.ProcessTransportBioFinish

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {root s t : Slot.CPU} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes} {used : Nat} {env : Secure.Environment Slot.Mem} {reading : Clock.Reading}

theorem Offered.small (h : Offered root bs) : bs.length < 2^31 := by
  by_cases nil : bs.length = 0
  · omega
  have room := h.data.size
  have low : 0x100060130 ≤ (gpr root 6).toNat := h.data.low
  have rd := h.data.data.read (bs.length-1) (by omega)
  have bound : (bump (gpr root 6) (bs.length-1)).toNat + 1 ≤ 0x104000000 := rd.low
  rw [bump,BitVec.toNat_add_of_lt] at bound <;> simp only [BitVec.toNat_ofNat] at * <;> omega

theorem answerFull {n : Nat} {offered : Word} (pos : 0 < n) (small : n < 2^31)
    (eq : offered.toNat = n) :
    (answer (BitVec.ofNat 64 n) offered).setWidth 32 = BitVec.ofNat 32 n ∧
      ((answer (BitVec.ofNat 64 n) offered).setWidth 32).toInt = (n : Int) := by
  have e : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have p : 0 < (BitVec.ofNat 64 n).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega),e]
    omega
  have count : (answer (BitVec.ofNat 64 n) offered).setWidth 32 = BitVec.ofNat 32 n := by
    rw [answer,ite_eq_left ⟨p,by omega⟩]
    have low (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by simp
    rw [low,BitVec.setWidth_ofNat_of_le (by decide)]
  have e' : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ⟨count,by rw [count,BitVec.toInt_eq_toNat_of_lt (by omega),e']⟩

structure Report (root t : Slot.CPU) (cfg : FilterConfig) (z : Socket) (peer : Peer)
    (bs rest : Bytes) (used : Nat) : Prop where
  out : Binary.Returned root t Secure.dataStart
  writes : SendWrites root t (stackPtr root).toNat 376
  state : Sending t cfg z peer (stackPtr root).toNat (gpr root 6) bs rest used
  result : (Dead t ∧ gpr t 0 = 0xffff9400) ∨
    (used = bs.length ∧ z.q.pending = rest ∧
      ((bs.length = 0 ∧ gpr t 0 = 0xffff9400) ∨
       (0 < bs.length ∧ (dword t 0).toInt = (bs.length : Int))))

theorem Offered.report (h : Offered root bs)
    (dispatch : Dispatch env root s 43 (stackTop root) reading)
    (endAt : Ended s t cfg z peer (stackPtr root).toNat (gpr root 6) bs rest used) :
    ∃ u, CertWalk t u ∧ Report root u cfg z peer bs rest used := by
  obtain ⟨u,w,out,mem,res⟩ := dispatch.finish h.frame (by decide) h.limit h.safe endAt.out
  have room := stackBound h.frame
  have floorBound : 0x100060128 ≤ Binary.floor := by decide
  have dist := dispatch.dist
  have enter : SendWrites root s (stackPtr root).toNat 376 :=
    .stack dispatch.delta (by omega) (by omega) (Nat.le_refl _)
  have writes := enter.join (endAt.writes.expand (by omega) (by omega))
  refine ⟨u,w,out,writes.join (.still mem),endAt.state.same mem,?_⟩
  rcases endAt.result with ⟨dead,error⟩|⟨eq,tail,ok⟩
  · exact .inl ⟨by unfold Dead; rw [mem,dead],by rw [res,error,answer_rejected]⟩
  refine .inr ⟨eq,tail,?_⟩
  by_cases nil : bs.length = 0
  · exact .inl ⟨nil,by rw [res,ok,nil]; exact answer_zero _⟩
  have pos := Nat.pos_of_ne_zero nil
  exact .inr ⟨pos,by rw [dword,res,ok]; exact (answerFull pos h.small h.length).2⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
