import Kernel.Proofs.FsRunReadChunk

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Destination (x : View) (i : Nat) (s d : Addr) : Prop where
  separate : Separate s 80 d (length x i)
  above : 0x629300 ≤ d.toNat
  region : (x.regs[2] = d ∧ Inside Workspace d (length x i)) ∨
    (BusMemory.High x.regs[2] d (length x i) ∧ 47*2^30 ≤ d.toNat)
  present : ∀ j, j < length x i → (peek x.ram (d+bump j)).isSome

def block (x : View) (i k : Nat) := inoBlk x.ram i (pos x k/4096)

structure Located (x : View) (i : Nat) (s ret d : Addr) (k : Nat) (y : View) : Prop
    extends Work x i s ret d k y where
  pc : y.pc = if block x i k = 0 then 0x203443 else 0x2033d0
  off : y.regs[15] = x.regs[6]
  done : y.regs[14] = bump k
  more : k < length x i
  bytes : y.regs[12] = bump (part x i k)
  dst : y.regs[7] = x.regs[2]+bump k
  offset : y.regs[0] = bump (pos x k%4096)
  number : y.regs[1] = (block x i k).setWidth 64

variable {x y z : View} {i k : Nat} {s ret d : Addr}

theorem block_read (h : Loop x i s ret d k y) (hi : i < 256) (st : Stack s)
    (dst : Destination x i s d) (idx : pos x k/4096 < 2048) :
    memLoad y.ram (blkAddr i (pos x k/4096)) 32 = block x i k := by
  have lo := st.lo
  have above := dst.above
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi idx
  apply h.data.frame.load
  refine ⟨by omega,by omega,?_⟩
  intro a l u
  unfold outside Window
  omega

theorem block_branch (af : Bool) (v : BitVec 32) :
    (if condHolds 5 (testSpec af v v) then 0x2033d0#64 else 0x203443#64) =
    if v = 0 then 0x203443#64 else 0x2033d0#64 := by
  change (if (!(v &&& v == 0)) then 0x2033d0#64 else 0x203443#64) = _
  rw [BitVec.and_self]
  by_cases eq : v = 0
  · subst v; rfl
  · rw [beq_eq_false_iff_ne.mpr eq,ite_eq_right eq]; rfl

theorem lookup (h : Loop x i s ret d k y) (hi : i < 256) (st : Stack s)
    (dst : Destination x i s d) (idx : pos x k/4096 < 2048) (v : Sized x i k y z) :
    Cert 5 z (Located x i s ret d k) := by
  have base := (v.rest 13 (by decide) (by decide)).trans h.base
  have bp := (v.rest 5 (by decide) (by decide)).trans h.bp
  have step := (v.rest 14 (by decide) (by decide)).trans h.done
  have addr : bump (8296*i) + (bump (pos x k/4096) <<< 2) + 0x222b48#64 =
      blkAddr i (pos x k/4096) := blk_addr i _
  have bytes : memLoad z.ram (blkAddr i (pos x k/4096)) 32 = block x i k :=
    v.ram.symm ▸ block_read h hi st dst idx
  have savedPtr : memLoad z.ram (s+16#64) 64 = x.regs[2] := by rw [v.ram]; exact h.words.dst
  apply Cert.atPc v.pc
  slot_step ip20342f with [Direct.RandomRun.load32X,base,v.index,addr,bytes]
  · exact (Direct.FsRecovery.Inode.slot hi idx).mono fun _ => .inl
  slot_step ip203437 with [bp,BitVec.add_assoc,savedPtr]
  · exact (st.area.sub 16 8 (by decide)).mono (fun _ => Workspace.input)
  slot_step ip20343b with [step]
  slot_step ip20343f with [Direct.PrepMap.test32]
  refine Cert.jcc ip203441 0x2033d0 0x203443 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,block_branch _ _,?_,?_,h.more,?_,?_,?_,?_⟩
  · simpa using (v.rest 4 (by decide) (by decide)).trans h.sp
  · simpa using bp
  · simpa using (v.rest 3 (by decide) (by decide)).trans h.count
  · simpa using base
  · intro j hj free
    have a : 1 ≠ j := fun eq => free (by simp [changes,eq])
    have b : 2 ≠ j := fun eq => free (by simp [changes,eq])
    have c : 7 ≠ j := fun eq => free (by simp [changes,eq])
    have keep : j ∉ [0,1,2,12] := by simp [changes] at free ⊢; omega
    simpa [a,b,c] using (v.rest j hj keep).trans (h.rest j hj free)
  · rw [v.ram]; exact h.words
  · rw [v.ram]; exact h.data
  · simpa using (v.rest 15 (by decide) (by decide)).trans h.off
  · simpa using step
  · simpa using v.count
  · simp
  · simpa using v.offset
  · simp

theorem locate (h : Loop x i s ret d k y) (hi : i < 256) (st : Stack s)
    (dst : Destination x i s d) (fs : RamfsInv poolWords x.ram) :
    Cert 15 y (Located x i s ret d k) := by
  have idx := file_index h.more hi fs
  exact (chunk h idx).bind (m := 5) (fun _ v => lookup h hi st dst idx v)

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
