import Kernel.Proofs.ColdGuardRngWriteEntry
import Kernel.Proofs.FsRunReadLookup

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def initial (s : Addr) (x : View) (i : Nat) : Ram :=
  memStore (saved s x) (s+80) (bump (8296*i))

def fileEnd (x : View) (i : Nat) : Nat := (inoSize x.ram i).toNat

def finalBlock (x : View) (i : Nat) := inoBlk x.ram i (fileEnd x i/4096)

structure GapRegs (x : View) (s : Addr) (y : View) : Prop where
  sp : y.regs[4] = s+16
  bp : y.regs[5] = s+128
  bx : y.regs[3] = x.regs[6]
  r14 : y.regs[14] = x.regs[1]
  upper : Upper x y

structure Compared (x : View) (s : Addr) (i : Nat) (y : View) : Prop
    extends GapRegs x s y where
  pc : y.pc = if x.regs[6].toNat ≤ fileEnd x i then 0x20353f else 0x2034d2
  ax : y.regs[0] = bump (fileEnd x i)
  ram : y.ram = initial s x i

structure Masked (x : View) (s : Addr) (i : Nat) (y : View) : Prop
    extends GapRegs x s y where
  pc : y.pc = if fileEnd x i%4096 = 0 then 0x20353f else 0x2034dc
  ax : y.regs[0] = bump (fileEnd x i)
  cx : y.regs[1] = bump (fileEnd x i%4096)
  ram : y.ram = initial s x i

structure Located (x : View) (s : Addr) (i : Nat) (y : View) : Prop
    extends GapRegs x s y where
  pc : y.pc = if finalBlock x i = 0 then 0x20353f else 0x2034f2
  ax : y.regs[0] = bump (fileEnd x i)
  cx : y.regs[1] = bump (fileEnd x i%4096)
  si : y.regs[6] = (finalBlock x i).setWidth 64
  ram : y.ram = initial s x i

variable {x y : View} {s : Addr} {i : Nat}

theorem initial_frame (x : View) (i : Nat) (st : Stack s) :
    Frame (fun p => ¬ Window s.toNat 136 p) x.ram (initial s x i) := by
  have bound := st.hi
  unfold initial
  exact Frame.afterWrite _ _ _ (saved_frame x st) (by simp [BitVec.toNat_add]; omega)
    (by simp [Window,BitVec.toNat_add]; intros; omega)

theorem initial_keep (x : View) (i : Nat) (s p : Addr) (h : (peek x.ram p).isSome) :
    (peek (initial s x i) p).isSome :=
  memStore_isSome _ _ _ _ (saved_keep x s p h)

theorem initial_size (x : View) (st : Stack s) (hi : i < 256) :
    memLoad (initial s x i) (inodeAddr i + 8#64) 64 = inoSize x.ram i := by
  have bounds := inodeAddr_bounds hi
  have lo := st.lo
  apply (initial_frame x i st).load
  apply Inside.plus (by omega) (by omega)
  intro a _ ub overlap
  unfold Window at overlap
  omega

theorem compareSize (st : Stack s) (hi : i < 256) (h : Limited x s y)
    (room : x.regs[6].toNat + x.regs[1].toNat ≤ 0x800000)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Cert 6 y (Compared x s i) := by
  have idx := (congrArg (fun r : Addr => r.setWidth 32) h.di).trans arg
  have rd : memLoad (memStore y.ram (s+80#64) (BitVec.ofNat 64 (8296*i)))
      (inodeAddr i + 8#64) 64 = inoSize x.ram i := by
    rw [h.ram]; exact initial_size x st hi
  apply Cert.atPc (h.pc.trans (ite_eq_right (Nat.not_lt_of_le room)))
  slot_step ip2034b9 with []
  slot_step ip2034bb with [Direct.FsRecovery.Inode.scale hi idx]
  slot_step ip2034c2 with [h.bp,BitVec.add_assoc]
  · exact st.area.sub 80 8 (by decide)
  slot_step ip2034c6 with [Direct.FsRecovery.Inode.size_ea,rd]
  · exact ((Direct.FsRecovery.Inode.inode hi).sub 8 8 (by decide)).mono fun _ => .inl
  slot_step ip2034cd with [h.bx]
  refine Cert.jcc ip2034d0 0x20353f 0x2034d2 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_jae,decide_eq_true_eq]
  refine .done ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simp [bump,fileEnd]
  · simp only [h.ram]; rfl

theorem maskFlag (af : Bool) (n : Nat) :
    condHolds 4 (andSpec af ((bump n).setWidth 32) 0xfff#32).2 =
      decide (n%4096 = 0) := by
  change (((bump n).setWidth 32 &&& 0xfff#32) == 0) = _
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  have low : (((bump n).setWidth 32 &&& 0xfff#32).toNat) = n%4096 := by
    rw [BitVec.toNat_and,show (0xfff#32).toNat = 2^12-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_setWidth,bump,BitVec.toNat_ofNat]
    omega
  rw [← low]
  exact ⟨fun e => by rw [e]; rfl,fun e => BitVec.eq_of_toNat_eq e⟩

theorem maskSize (h : Compared x s i y) (gap : fileEnd x i < x.regs[6].toNat) :
    Cert 3 y (Masked x s i) := by
  apply Cert.atPc (h.pc.trans (ite_eq_right (Nat.not_le_of_lt gap)))
  slot_step ip2034d2 with [h.ax]
  slot_step ip2034d4 with [Direct.PrepMemory.andImm32,FsRun.Read.masked,FsRun.Read.wide_mask]
  refine Cert.jcc ip2034da 0x20353f 0x2034dc (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,maskFlag,decide_eq_true_eq]
  refine .done ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_,h.ram⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simpa using h.ax
  · first | (simp; done) | simp [FsRun.Read.wide_mask]

theorem locateGap (st : Stack s) (hi : i < 256) (h : Masked x s i y)
    (idx : fileEnd x i/4096 < 2048) (nz : fileEnd x i%4096 ≠ 0) :
    Cert 6 y (Located x s i) := by
  have base : memLoad y.ram (s+80#64) 64 = bump (8296*i) := by
    rw [h.ram]; exact word64_at _ _ _
  have addr : bump (8296*i) + (bump (fileEnd x i/4096) <<< 2) + 0x222b48#64 =
      blkAddr i (fileEnd x i/4096) := blk_addr i _
  have rd : memLoad y.ram (blkAddr i (fileEnd x i/4096)) 32 = finalBlock x i := by
    have lo := st.lo
    have := inodeAddr_bounds hi
    have := blkAddr_bounds hi idx
    rw [h.ram]
    apply (initial_frame x i st).load
    refine ⟨by omega,by omega,?_⟩
    intro a l u overlap
    unfold Window at overlap
    omega
  apply Cert.atPc (h.pc.trans (ite_eq_right nz))
  slot_step ip2034dc with [h.ax]
  slot_step ip2034df with [FsRun.Read.block_index idx]
  slot_step ip2034e3 with [h.bp,BitVec.add_assoc,base]
  · exact st.inputs.sub 80 8 (by decide)
  slot_step ip2034e7 with [addr,rd]
  · exact (Direct.FsRecovery.Inode.slot hi idx).mono fun _ => .inl
  have zero (af : Bool) (v : BitVec 32) : condHolds 4 (testSpec af v v) = (v == 0) := by
    change (v &&& v == 0) = _
    rw [BitVec.and_self]
  slot_step ip2034ee with [Direct.PrepMap.test32]
  refine Cert.jcc ip2034f0 0x20353f 0x2034f2 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,zero,beq_iff_eq]
  refine .done ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,h.ram⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simpa using h.ax
  · simpa using h.cx
  · simp

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
