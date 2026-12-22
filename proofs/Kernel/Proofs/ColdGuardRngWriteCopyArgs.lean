import Kernel.Proofs.ColdGuardRngWriteChunk
import Kernel.Proofs.RandomRunUserBytes

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def part (x : View) (k : Nat) := chunkLen x.regs[6] x.regs[1] k

def copyPa (m : Ram) (i : Nat) (off : Addr) (k : Nat) :=
  blockPa (blockWord m i off k) + bump (inPage off k)

def copyDest (m : Ram) (i : Nat) (off : Addr) (k : Nat) :=
  kva (blockPa (blockWord m i off k)) + bump (inPage off k)

structure CopyArgs (x : View) (s : Addr) (i k : Nat) (m : Ram) (y : View) : Prop
    extends LoopRegs x s k y where
  pc : y.pc = 0x2035b9
  dst : y.regs[7] = copyDest m i x.regs[6] k
  src : y.regs[6] = x.regs[2] + bump k
  len : y.regs[2] = bump (part x k)
  count : y.regs[13] = bump (part x k)
  ram : y.ram = m

variable {w : InitialWorld} {x y : View} {m : Ram} {s : Addr} {i k : Nat}

theorem copySpan (st : State w m) (hi : i < 256) (ordinary : i ≠ 2)
    (idx : blockIndex x.regs[6] k < 2048) (more : k < x.regs[1].toNat)
    (nz : blockWord m i x.regs[6] k ≠ 0) :
    PoolSpan w (copyDest m i x.regs[6] k) (copyPa m i x.regs[6] k) (part x k) :=
  data_span st.boot.fs st.boot.key hi ordinary idx (chunkBounds x.regs[6] more).2.1 nz

theorem copySource (st : Stack s) (ptr : x.regs[2] = 0x629980)
    (bound : x.regs[1].toNat ≤ 4096) (more : k < x.regs[1].toNat) :
    Inside Inputs (x.regs[2]+bump k) (part x k) ∧
    Separate s 16 (x.regs[2]+bump k) (part x k) := by
  have area : Inside Inputs 0x629980 4096 := RandomRun.bufferInside 4096
  have fit : k + part x k ≤ x.regs[1].toNat := (chunkBounds x.regs[6] more).2.2
  have := st.lo
  have := st.hi
  rw [ptr]
  refine ⟨area.sub _ _ (by omega),?_⟩
  unfold Separate bump
  rw [addr_sum _ _ (by simp; omega)]
  change _ ∧ 0x629980 + k + _ ≤ _ ∧ (_ ≤ 0x629980 + k ∨ 0x629980 + k + _ ≤ _)
  omega

theorem copyArgs (h : Piece x s i k y) (pc : y.pc = 0x203580) (st : Stack s)
    (hi : i < 256) (idx : blockIndex x.regs[6] k < 2048)
    (base : poolBase y.ram = 0x100000000) :
    Cert 14 y (CopyArgs x s i k y.ram) := by
  have rd : memLoad y.ram 0x20d000#64 64 = 0x100000000#64 := base
  have word : memLoad y.ram (blkAddr i (blockIndex x.regs[6] k)) 32 =
      blockWord y.ram i x.regs[6] k := rfl
  have shift (f : StatusFlags) (of af : Bool) (v : Addr) :
      (shlSpec f of af 12 v).1 = v <<< 12 := rfl
  have test (af : Bool) (v : Addr) : condHolds 4#4 (testSpec af v v) = (v == 0) :=
    Direct.Form.test_equal _ _
  have buf : memLoad y.ram (s+32#64) 64 = x.regs[2] := h.locals.buf
  apply Cert.atPc pc
  slot_step ip203580 with [h.ptr,word]
  · exact (Direct.FsRecovery.Inode.slot hi idx).mono fun _ => .inl
  slot_step ip203582 with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value]
  slot_step ip203584 with [shift]
  slot_step ip203588 with [Direct.Form.addLoad64,rd]
  · refine ⟨by decide,by decide,fun p a b => Records.input ?_⟩
    change 0x20d000 ≤ p.toNat at a
    change p.toNat < 0x20d000+8 at b
    unfold Records
    omega
  slot_step ip20358f with []
  slot_step ip203592 with []
  slot_step ip203596 with []
  have addHigh (p : Addr) : p + 0xffff800000000000#64 = 0xffff800000000000#64 + p := BitVec.add_comm _ _
  slot_step ip2035a0 with [addHigh]
  slot_step ip2035a4 with []
  slot_step ip2035a7 with [test]
  slot_step ip2035ab with [h.offset]
  slot_step ip2035ae with [h.bp,BitVec.add_assoc,buf]
  · exact st.inputs.sub 32 8 (by decide)
  slot_step ip2035b2 with [h.done]
  slot_step ip2035b6 with [h.count]
  refine .done ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl,?_,?_,?_,?_,rfl⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simpa using h.done
  · simpa using h.limit
  · simp [copyDest,kva,blockPa]
    first | rfl | (split <;> first | rfl | (split <;> first | rfl | contradiction))
  · simp
  · simp [part]
  · simpa [part] using h.count

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
