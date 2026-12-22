import Kernel.Proofs.ColdGuardRngWriteStart

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def blockIndex (off : Addr) (k : Nat) := (off.toNat+k)/4096

def inPage (off : Addr) (k : Nat) := (off.toNat+k)%4096

def chunkLen (off len : Addr) (k : Nat) :=
  min (len.toNat-k) (4096-inPage off k)

def blockWord (m : Ram) (i : Nat) (off : Addr) (k : Nat) :=
  inoBlk m i (blockIndex off k)

structure AtTest (x : View) (s : Addr) (k : Nat) (y : View) : Prop
    extends LoopRegs x s k y where
  pc : y.pc = if x.regs[1].toNat ≤ k then 0x203771 else 0x2035d7
  left : y.regs[0] = bump (x.regs[1].toNat-k)

structure Sized (x : View) (s : Addr) (k : Nat) (y : View) : Prop
    extends LoopRegs x s k y where
  pc : y.pc = 0x2035f9
  index : y.regs[1] = bump (blockIndex x.regs[6] k)
  offset : y.regs[10] = bump (inPage x.regs[6] k)
  count : y.regs[13] = bump (chunkLen x.regs[6] x.regs[1] k)

structure Piece (x : View) (s : Addr) (i k : Nat) (y : View) : Prop
    extends LoopRegs x s k y where
  ptr : y.regs[2] = blkAddr i (blockIndex x.regs[6] k)
  offset : y.regs[10] = bump (inPage x.regs[6] k)
  count : y.regs[13] = bump (chunkLen x.regs[6] x.regs[1] k)
  locals : Locals x s i y.ram

structure Checked (x : View) (s : Addr) (i k : Nat) (m : Ram) (y : View) : Prop
    extends Piece x s i k y where
  pc : y.pc = if blockWord m i x.regs[6] k = 0 then 0x203616 else 0x203580
  ram : y.ram = m

variable {x y z : View} {s off len : Addr} {i k : Nat}

theorem chunkBounds (off : Addr) (more : k < len.toNat) :
    0 < chunkLen off len k ∧ inPage off k + chunkLen off len k ≤ 4096 ∧
    k + chunkLen off len k ≤ len.toNat := by
  unfold chunkLen inPage
  omega

theorem blockBound (room : off.toNat + len.toNat ≤ 0x800000) (more : k < len.toNat) :
    blockIndex off k < 2048 := by
  unfold blockIndex
  omega

theorem loop_test (h : Loop x s i k y) (fit : k ≤ x.regs[1].toNat) :
    Cert 3 y (fun z => AtTest x s k z ∧ z.ram = y.ram) := by
  have small := x.regs[1].isLt
  have range : (bump k).toNat = k := addr_nat (by omega)
  have eq : x.regs[1] - bump k = bump (x.regs[1].toNat-k) := by
    simpa [bump] using FsRun.Read.remaining fit
  apply Cert.atPc h.pc
  slot_step ip2035cb with [h.r14]
  slot_step ip2035ce with [Direct.UserMap.sub64,h.done,eq]
  refine Cert.jcc32 ip2035d1 0x203771 0x2035d7 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,FsRun.Read.eof_branch,range]
  refine .done ⟨⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl,?_⟩,rfl⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simpa using h.done
  · simpa using h.limit
  · first | (simp; done) | simp [eq]

theorem chunkChoice (off len : Addr) (k : Nat) :
    let avail := 0x1000#64 - bump (inPage off k)
    let left := bump (len.toNat-k)
    (if condHolds 3#4 (cmpSpec avail left) then left else avail) =
      bump (chunkLen off len k) := by
  have small := len.isLt
  have room : inPage off k ≤ 4096 := by unfold inPage; omega
  have amount : 0x1000#64 - bump (inPage off k) = bump (4096-inPage off k) :=
    FsRun.Read.remaining room
  dsimp only
  rw [show 3#4 = (3 : BitVec 4) from rfl,PrepParams.cmp_jae,amount,chunkLen]
  have a : (bump (len.toNat-k)).toNat = len.toNat-k := addr_nat (by omega)
  have b : (bump (4096-inPage off k)).toNat = 4096-inPage off k := addr_nat (by omega)
  simp only [a,b,decide_eq_true_eq]
  split
  · rename_i le; rw [Nat.min_eq_left le]
  · rename_i gt; rw [Nat.min_eq_right (Nat.le_of_not_ge gt)]

theorem sizeChunk (h : AtTest x s k y) (more : k < x.regs[1].toNat)
    (idx : blockIndex x.regs[6] k < 2048) :
    Cert 8 y (fun z => Sized x s k z ∧ z.ram = y.ram) := by
  have cur : y.regs[12]+y.regs[3] = bump (x.regs[6].toNat+k) := by
    rw [h.done,h.bx,FsRun.Read.current]
  have index : bump (x.regs[6].toNat+k) >>> 12 = bump (blockIndex x.regs[6] k) :=
    FsRun.Read.block_index idx
  have choose := chunkChoice x.regs[6] x.regs[1] k
  dsimp only [inPage] at choose
  apply Cert.atPc (h.pc.trans (ite_eq_right (Nat.not_le_of_lt more)))
  slot_step ip2035d7 with [cur]
  slot_step ip2035db with [Direct.PrepCert.Form.move32X]
  slot_step ip2035de with [Direct.IngressFilter.andImm32X,FsRun.Read.masked,FsRun.Read.wide_mask]
  slot_step ip2035e5 with []
  slot_step ip2035eb with [Direct.UserMap.sub64,FsRun.Read.wide_mask]
  slot_step ip2035ee with [h.left]
  slot_step ip2035f1 with [h.left,choose]
  slot_step ip2035f5 with [index]
  refine .done ⟨⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl,?_,?_,?_⟩,rfl⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simpa using h.done
  · simpa using h.limit
  · first | (simp; done) | simp [index]
  · first | (simp; rfl) | simp [FsRun.Read.wide_mask,inPage]
  · first | (simp; done) | simp [choose]

theorem lookup (h : Sized x s k y) (st : Stack s) (hi : i < 256)
    (idx : blockIndex x.regs[6] k < 2048) (localWords : Locals x s i y.ram) :
    Cert 5 y (Checked x s i k y.ram) := by
  have addr : bump (8296*i) + (bump (blockIndex x.regs[6] k) <<< 2) + 0x222b48#64 =
      blkAddr i (blockIndex x.regs[6] k) := blk_addr i _
  have base : memLoad y.ram (s+80#64) 64 = bump (8296*i) := localWords.scale
  apply Cert.atPc h.pc
  slot_step ip2035f9 with [h.bp,BitVec.add_assoc,base]
  · exact st.inputs.sub 80 8 (by decide)
  slot_step ip2035fd with [h.index]
  slot_step ip203601 with [addr]
  slot_step ip203608 with [Direct.ProcessRun.cmpDword,h.index,addr]
  · exact (Direct.FsRecovery.Inode.slot hi idx).mono fun _ => .inl
  refine Cert.jcc32 ip203610 0x203580 0x203616 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  refine .done ⟨⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_,localWords⟩,
    Direct.FsRecovery.Inode.cmp_nonzero _ _ _,rfl⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simpa using h.done
  · simpa using h.limit
  · first | (simp; done) | simp [addr]
  · simpa using h.offset
  · simpa using h.count

theorem chunk (h : Loop x s i k y) (st : Stack s) (hi : i < 256)
    (room : x.regs[6].toNat + x.regs[1].toNat ≤ 0x800000) (more : k < x.regs[1].toNat) :
    Cert 16 y (Checked x s i k y.ram) := by
  have idx := blockBound room more
  refine (loop_test h (Nat.le_of_lt more)).bind (m := 13) ?_
  rintro u ⟨test,ram⟩
  refine (sizeChunk test more idx).bind (m := 5) ?_
  rintro v ⟨size,mem⟩
  have eq := mem.trans ram
  rw [← eq]
  exact lookup size st hi idx (by rw [eq]; exact h.locals)

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
