import Harness.Proofs.ServiceHttpStack
import Harness.Proofs.Broker.PutBlock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Launch.Machine (textEnd)
open ToolsArgs (Instruction)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j n lo hi : Nat} {x : Word}
    {op : Instruction σ} {v : BitVec n}

theorem At.store [Separate σ] (h : At s i) (next : Nat) (x : Word) (v : BitVec n)
    (w : DataWritable s x (n/8)) (lo : textEnd ≤ x.toNat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨(Operand.mem x : Operand n),v⟩]) :
    ∃ t, At t next ∧ PutBlock s t next x v := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have regs : gpr t = gpr s := funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl
  have st : PutBlock s t next x v := ⟨step,r,e.rip.trans dst,regs,m,w⟩
  have ch := st.change.expand lo (Nat.le_refl _)
  exact ⟨t,⟨ch.mapped h.mapped (by rw [ServiceElf.address,ServiceElf.width]; decide)
    (by decide),r,h.wide,st.rip⟩,st⟩

theorem readBack (st : PutBlock s t j x v) (multiple : n % 8 = 0) (small : n ≤ 128) :
    memLoad t.external x n = v := by
  rw [st.mem]
  exact memLoad_memStore_of_accessible _ _ multiple small _ st.access.mem st.access.low

theorem loadBefore (ch : Binary.Change s t lo hi) (x : Word) (n : Nat)
    (bound : x.toNat + n/8 ≤ lo) (small : lo ≤ 2^64) :
    memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro i lt
  have bound' : i < n/8 := lt
  unfold memByte
  rw [ch.other]
  left
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

structure SlotsWritable (s : X86.State σ) (p : Word) : Prop where
  low : textEnd ≤ p.toNat
  high : p.toNat + 28 ≤ 2^64
  base : DataWritable s p 8
  used : DataWritable s (p + 8) 8
  cap : DataWritable s (p + 16) 8
  flag : DataWritable s (p + 24) 4

structure EmptyHeader (s : X86.State σ) (p buf : Word) : Prop where
  base : memLoad s.external p 64 = buf
  used : memLoad s.external (p+8) 64 = 0
  cap : memLoad s.external (p+16) 64 = 1408
  flag : memLoad s.external (p+24) 32 = 0

structure Setup (s t : X86.State σ) : Prop where
  walk : Walk s t
  here : At t 0x1af0
  change : Binary.Change s t (descriptor s).toNat ((descriptor s).toNat + 28)
  regs : gpr t = setReg (setReg (setReg (gpr s) 15 (gpr s 6)) 13 (gpr s 7)) 0 (stackBuf s)
  init : EmptyHeader t (descriptor s) (stackBuf s)

variable [StackModel σ]

theorem startCall (h : At s 0x1af0) (slot : DataWritable s (pushAddr s) 8) :
    ∃ t, Called s s t 0x1af0 0x1325 0x1af5 := by
  obtain ⟨t,p⟩ := h.call slot 0x1325 0x1af5 0xfffff830 (pinned1af0 h.wide) rfl rfl (by decide)
  exact ⟨t,h.start,rfl,p⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
