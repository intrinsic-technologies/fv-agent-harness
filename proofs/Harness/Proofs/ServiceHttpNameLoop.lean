import Harness.Proofs.ServiceHttpNameChar

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : UInt8} {xs ys : Bytes} {i n : Nat}

structure NamePosition (s : X86.State σ) (i : Nat) (xs : Bytes) : Prop where
  here : FrameAt s 0x1cb4
  index : gpr s 15 = BitVec.ofNat 64 i
  len : gpr s 13 = BitVec.ofNat 64 (i + xs.length)
  base : gpr s 2 = lineBuf
  bound : i + xs.length < 8193
  data : ByteSource s (bump lineBuf i) xs
  clean : 0 ∉ xs

theorem NamePosition.byte (p : NamePosition s i (x::xs)) :
    DataReadable s (nameAddr s) 1 ∧ memLoad s.external (nameAddr s) 8 = x.toBitVec ∧ x ≠ 0 := by
  have addr : nameAddr s = bump lineBuf i := by
    rw [nameAddr,p.index,p.base,BitVec.shiftLeft_zero]
    change BitVec.ofNat 64 i + lineBuf + 0#64 = _
    rw [BitVec.add_zero,BitVec.add_comm]; rfl
  have read := p.data.read 0 (by simp)
  have val := resident8 p.data.data 0 (by simp)
  rw [bump_zero] at read val
  rw [addr]
  exact ⟨read,val,fun e => p.clean (List.mem_cons.mpr (.inl e.symm))⟩

theorem NamePosition.next (p : NamePosition s i (x::xs)) (step : Local s t 0x1cb4 0)
    (idx : gpr t 15 = BitVec.ofNat 64 (i+1)) (len : gpr t 13 = gpr s 13)
    (base : gpr t 2 = lineBuf) : NamePosition t (i+1) xs := by
  have bound := p.bound
  rw [List.length_cons] at bound
  have low : lineBuf.toNat + 8193 ≤ globalEnd := by decide
  have ptr : (bump lineBuf i).toNat = lineBuf.toNat + i := p.here.space.line.address (by omega)
  have src := p.data.move step.ch (by rw [List.length_cons]; omega) (by decide)
  have n : i+1+xs.length = i+(x::xs).length := by rw [List.length_cons]; omega
  exact ⟨step.here,idx,by rw [len,p.len,n],base,by omega,
    by rw [bump_add]; exact src.drop (i := 1) (by simp),
    fun h => p.clean (List.mem_cons_of_mem x h)⟩

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
