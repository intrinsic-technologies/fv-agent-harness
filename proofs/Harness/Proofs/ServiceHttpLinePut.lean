import Harness.Proofs.ServiceHttpGetByte

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (globalEnd)
open ServiceElf.Ops

abbrev afterLine := lineBuf.toNat + 8193

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {xs pre : Bytes} {x : Word}
    {c : UInt8} {i j n lo hi : Nat}

theorem putByteExtends [Separate σ] (st : PutBlock s t j (bump x pre.length) c.toBitVec)
    (old : Resident s.external x pre) (addr : (bump x pre.length).toNat = x.toNat + pre.length) :
    Resident t.external x (pre ++ [c]) := by
  apply (st.change.resident old (by omega) (Nat.le_of_lt (bump x pre.length).isLt)).append
  apply st.bytes (by decide) rfl
  intro i lt
  simp only [List.length_singleton] at lt
  have : i = 0 := by omega
  subst i
  exact (show ∀ b : UInt8, storedByte b.toBitVec 0 = b by decide) c

structure LineSlot (s : X86.State σ) (pre : Bytes) : Prop where
  pos : gpr s 15 = BitVec.ofNat 64 pre.length
  base : gpr s 14 = lineBuf
  old : Resident s.external lineBuf pre
  room : pre.length < 8193

omit [DataModel σ] trans event [MemoryModel σ] [Bindings] in
theorem LineSlot.addr (q : LineSlot s pre) :
    gpr s 15 + (gpr s 14 <<< (0 : Nat)) + 0 = bump lineBuf pre.length := by
  rw [q.pos,q.base,BitVec.shiftLeft_zero]
  change BitVec.ofNat 64 pre.length + lineBuf + 0#64 = _
  rw [BitVec.add_zero,BitVec.add_comm]; rfl

theorem writeLine (q : LineSlot s pre) (p : At s 0x2230) (space : LineSpace s)
    (byte : gpr s 0 = readWord (some c)) [Separate σ] :
    ∃ t, At t 0x2234 ∧ PutBlock s t 0x2234 (bump lineBuf pre.length) c.toBitVec := by
  have w := space.line.bytes _ q.room
  have low := space.line.address q.room
  have large : Launch.Machine.textEnd ≤ lineBuf.toNat := by decide
  have value : octet s 0 = c.toBitVec := by
    rw [octet,byte,readWord,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  apply p.store (op := op2230 p.wide) _ _ _ w (by omega) (pinned2230 p.wide)
    ⟨p.ip,by rw [← q.addr] at w; exact w⟩ rfl
  rw [← q.addr,← value]; rfl

theorem terminateLine (q : LineSlot s pre) (p : At s 0x2242) (space : LineSpace s)
    [Separate σ] :
    ∃ t, At t 0x2247 ∧ PutBlock s t 0x2247 (bump lineBuf pre.length) (0 : UInt8).toBitVec := by
  have w := space.line.bytes _ q.room
  have low := space.line.address q.room
  have large : Launch.Machine.textEnd ≤ lineBuf.toNat := by decide
  apply p.store (op := op2242 p.wide) _ _ _ w (by omega) (pinned2242 p.wide)
    ⟨p.ip,by rw [← q.addr] at w; exact w⟩ rfl
  rw [← q.addr]; rfl

structure LineWritten (s t : X86.State σ) (xs pre : Bytes) (c : UInt8) : Prop where
  delta : InputDelta s t afterLine (stackPtr s).toNat
  data : Resident t.external lineBuf (pre ++ [c])
  ahead : ReadAhead t xs
  count : metaCount t = metaCount s

theorem lineWritten [Separate σ] (q : LineSlot s pre) (space : LineSpace s)
    (top : globalEnd ≤ (stackPtr s).toNat) (r : ReadAhead s xs)
    (st : PutBlock s t j (bump lineBuf pre.length) c.toBitVec) : LineWritten s t xs pre c := by
  have addr := space.line.address q.room
  have low : metaPtr.toNat + 4 ≤ lineBuf.toNat := by decide
  have high : (bump lineBuf pre.length).toNat + 1 ≤ afterLine := by
    unfold afterLine; have := q.room; omega
  have ch : Binary.Change s t (bump lineBuf pre.length).toNat
      ((bump lineBuf pre.length).toNat + 1) := st.change
  have small := Nat.le_of_lt (bump lineBuf pre.length).isLt
  refine ⟨.localStore ch (Nat.le_trans (by decide : 0x10016067c ≤ lineBuf.toNat) (by omega))
    high (Nat.le_trans high (Nat.le_trans (by decide) top)) (Nat.le_trans high (by decide)),
    putByteExtends st q.old addr,keepAhead r ch (Nat.le_trans (by decide : endPtr.toNat+4 ≤ lineBuf.toNat) (by omega)) small,?_⟩
  rw [metaCount,loadBefore ch _ _ (by change metaPtr.toNat+4 ≤ _; omega) small]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
