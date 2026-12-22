import Harness.Proofs.ProcessOfferStackEntrySpec
import Harness.Proofs.ServiceSecureOpening

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {root s t : Slot.CPU} {i lo : Nat}

structure StartHistory (root s : Slot.CPU) : Prop where
  upper : Upper s (stackPtr s + 24) (startBank root (pcAt 0x1af5))
  loc : stackPtr s + 80 = stackBuf root
  unverified : memLoad s.external verifiedAddr 8 ≠ 1

theorem StartHistory.next (h : StartHistory root s) (p : Setup.State s i)
    (d : Binary.Change s t lo ((stackPtr s).toNat + 24))
    (sp : stackPtr t = stackPtr s)
    (flag : memLoad t.external verifiedAddr 8 = memLoad s.external verifiedAddr 8) :
    StartHistory root t := by
  refine ⟨?_,by rw [sp,h.loc],by rw [flag]; exact h.unverified⟩
  rw [sp]
  apply h.upper.move d
  rw [BitVec.toNat_add_of_lt (by exact p.fit)]
  exact Nat.le_refl _

theorem StartHistory.continueSetup (h : StartHistory root s) (p : Setup.State s i)
    (step : Setup.Continuing s t) : StartHistory root t :=
  h.next p step.delta.change step.sp step.same

theorem StartHistory.locals (h : StartHistory root s) (p : Setup.State s i) :
    ∃ x y z, Upper s (stackPtr s) (x :: y :: z :: startBank root (pcAt 0x1af5)) := by
  refine ⟨memLoad s.external (stackPtr s) 64,memLoad s.external (stackPtr s + 8) 64,
    memLoad s.external (stackPtr s + 16) 64,
    ⟨p.one.low,p.one.mem⟩,rfl,⟨p.two.low,p.two.mem⟩,rfl,?_⟩
  rw [BitVec.add_assoc]
  change Upper s (stackPtr s + 16) _
  refine ⟨⟨p.three.low,p.three.mem⟩,rfl,?_⟩
  rw [BitVec.add_assoc]
  exact h.upper

theorem StartHistory.handshake (h : StartHistory root s) (p : Setup.State s 0x157e)
    (call : Pushed s t SetupOp.handshake.fn.pc (pcAt 0x1583)) :
    gpr t 3 = 0 ∧ stackPtr t + 88 = stackBuf root ∧
    memLoad t.external verifiedAddr 8 ≠ 1 ∧
    ∃ x y z, Upper t (stackPtr t) (pcAt 0x1583 :: x :: y :: z :: startBank root (pcAt 0x1af5)) := by
  obtain ⟨x,y,z,vs⟩ := h.locals p
  obtain ⟨after,d,flags,_⟩ := p.toPoint.push call
  have sp : stackPtr t + 8 = stackPtr s := by rw [call.sp,pushAddr,BitVec.sub_add_cancel]
  refine ⟨(call.keep 3 (by decide)).trans p.bx,?_,?_,x,y,z,
    after.bank.used.1,after.bank.top,?_⟩
  · rw [← h.loc,← sp,BitVec.add_assoc] <;> rfl
  · rw [flags.byte (.inl rfl)]
    exact h.unverified
  · rw [sp]
    exact vs.move d.change (Nat.le_refl _)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof
