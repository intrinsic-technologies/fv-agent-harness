import Harness.Proofs.ServiceHttpHeader
import Harness.Proofs.ServiceHttpFinish

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (globalEnd Access Point)

abbrev rawPtr : Word := 0x100fe7db0

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u v root : X86.State σ} {key body : Bytes}
    {i j n lo hi : Nat} {ra p : Word}

def localBase (s : X86.State σ) := stackPtr s - 1496

structure BodyAt (s : X86.State σ) (p : Word) (body : Bytes) : Prop where
  src : ByteSource s p body
  low : 0x100166691 ≤ p.toNat
  high : p.toNat + body.length ≤ 0x100fe7db0
  positive : 0 < body.length
  bound : body.length ≤ bodyMax

theorem BodyAt.move (h : BodyAt s p body) (ch : Binary.Change s t lo hi)
    (bound : globalEnd ≤ lo) (small : lo ≤ 2^64) : BodyAt t p body :=
  ⟨h.src.move ch (Nat.le_trans h.high (Nat.le_trans (by decide) bound)) small,
    h.low,h.high,h.positive,h.bound⟩

structure PostInput (s : X86.State σ) (ra : Word) (key body : Bytes) : Prop where
  frame : Saved s 0x1a82 6 [ra]
  high : globalEnd + 1496 + 272 ≤ (stackPtr s).toNat
  tls : Access s
  room : Lower s (localBase s) 34
  buffer : RequestSpace s (localBase s) (localBase s + 1416)
  slots : SlotsWritable s (localBase s + 1416)
  decimal : ∀ x : Word, (localBase s).toNat ≤ x.toNat + 34 →
    x.toNat + 27 < (localBase s).toNat → DataReadable s x 1 ∧ DataWritable s x 1
  input : WritableRange s inBuf 16396
  line : WritableRange s lineBuf 8193
  literals : ReadOnlyMapped s
  keyData : KeyAt s key
  wire : BodyAt s (gpr s 6) body
  access : gpr s 7 = accessPtr
  output : gpr s 1 = rawPtr
  count : (dword s 2).toNat = body.length

theorem PostInput.valid (p : PostInput s ra key body) : accepted s = true := by
  have len : (keyLen s).toNat = key.length := by rw [keyLen,p.access]; exact p.keyData.size
  rw [accepted,len,p.count]
  simp only [lengths,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨p.keyData.pos,p.keyData.bound⟩,p.wire.positive⟩,p.wire.bound⟩

theorem PostInput.distance (p : PostInput s ra key body) :
    (localBase s).toNat + 1496 = (stackPtr s).toNat := by
  have := p.high
  rw [localBase,BitVec.toNat_sub_of_le (by change 1496 ≤ (stackPtr s).toNat; omega)]
  change (stackPtr s).toNat - 1496 + 1496 = _
  omega

theorem SlotsWritable.move (a : SlotsWritable s p) (ch : Binary.Change s t lo hi) :
    SlotsWritable t p :=
  ⟨a.low,a.high,ch.write a.base,ch.write a.used,ch.write a.cap,ch.write a.flag⟩

structure PostFrame (root s : X86.State σ) (ra : Word) (i : Nat) : Prop where
  point : Point s i 34 []
  sp : stackPtr s = localBase root
  dist : (stackPtr s).toNat + 1496 = (stackPtr root).toNat
  aligned : stackPtr s = stackBuf s
  upper : Upper s (stackPtr s + 0x5a8) (slots root ra)
  header : WritableRange s (stackPtr s) 1408
  input : WritableRange s inBuf 16396
  line : WritableRange s lineBuf 8193

structure BeforeHeader (root s : X86.State σ) (ra : Word) (i : Nat) (key body : Bytes) : Prop where
  frame : PostFrame root s ra i
  buf : RequestAt s (stackPtr s) (descriptor s) []
  scratch : Scratch s
  ro : ReadOnlyMapped s
  payload : BodyAt s (gpr s 15) body
  keyData : KeyAt s key
  access : gpr s 13 = accessPtr
  output : gpr s 14 = rawPtr
  num : (dword s 12).toNat = body.length

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem descriptorOffset (a : stackPtr s = stackBuf s) : descriptor s = stackPtr s + 1416 := by
  rw [a,descriptor,stackBuf,BitVec.add_assoc]; rfl

theorem PostFrame.slotAddr (q : PostFrame root s ra i) :
    (stackPtr s).toNat + 0x5a8 = (stackPtr s + 0x5a8).toNat := by
  have := q.dist
  have cap := (stackPtr root).isLt
  rw [BitVec.toNat_add_of_lt] <;> simp only [show (0x5a8 : Word).toNat = 1448 by rfl] <;> omega

theorem PostFrame.ptr (q : PostFrame root s ra i) :
    stackPtr s + 0x5a8 + 48 = stackPtr root := by
  have := q.dist
  have cap := (stackPtr root).isLt
  rw [BitVec.add_assoc,show (0x5a8 : Word) + 48 = 1496 by rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add_of_lt] <;> simp only [show (1496 : Word).toNat = 1496 by rfl] <;> omega

theorem PostFrame.change (q : PostFrame root s ra i) (h : At t j)
    (ch : Binary.Change s t lo hi) (cut : hi ≤ (stackPtr s).toNat + 1448)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) : PostFrame root t ra j := by
  have p := q.point
  refine ⟨⟨⟨h.mapped,h.wide,h.ready,h.ip,by rw [sp]; exact p.bank.free.move ch,trivial⟩,
      by rw [sp]; exact p.high,p.acc.next ch⟩,sp.trans q.sp,by rw [sp]; exact q.dist,?_,?_,
      by rw [sp]; exact q.header.move ch,q.input.move ch,q.line.move ch⟩
  · rw [sp,q.aligned,stackBuf,stackBuf,bp]
  · rw [sp]; exact q.upper.move ch (Nat.le_trans cut (Nat.le_of_eq q.slotAddr))

theorem PostFrame.cleanup (q : PostFrame root s ra 0x1b5f) : CleanupReady s := by
  have p := q.point
  exact ⟨⟨⟨p.mapped,p.wide,p.ready,p.rip,p.bank.free.fewer (by decide),trivial⟩,
    by have := p.high; omega,p.acc⟩,q.aligned,by rw [← q.aligned]; exact q.header,q.input,q.line⟩

theorem BeforeHeader.header (q : BeforeHeader root s ra i key body) : HeaderAt s i [] := by
  have p := q.frame.point
  exact ⟨⟨p.mapped,p.wide,p.ready,p.rip,p.bank.free.fewer (by decide),trivial⟩,
    by have := p.high; unfold globalEnd at this; omega,q.frame.aligned,q.buf⟩

theorem alignedOrigin (a : Entry s t ra) : stackPtr t = localBase s := by
  rw [localBase,← a.rsp,BitVec.add_assoc,show (0x5a8 : Word) + 48 = 1496 by rfl,
    BitVec.add_sub_cancel]

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
