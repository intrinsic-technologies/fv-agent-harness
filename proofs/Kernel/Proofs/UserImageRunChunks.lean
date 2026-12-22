import Kernel.Proofs.UserImageRunTransfer
import Kernel.Proofs.UserImageRunHugeSites

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def chunkPc (j : Nat) : Addr := if j = 512 then 0x20bd61 else 0x20bd40
def subpage (s : Fin 16) (i j : Nat) := large s i + bump (4096*j)

structure ChunkRegs (s d : Fin 16) (i j : Nat) (y : View) : Prop where
  sp : y.regs[4] = 0x123fe60
  bp : y.regs[5] = 0x123feb0
  index : y.regs[3] = bump i
  off : y.regs[12] = bump (4096*j)
  dst : y.regs[13] = large d i
  base : y.regs[14] = large d i
  src : y.regs[15] = large s i

structure Chunks (s d : Fin 16) (i : Nat) (x : View) (j : Nat) (y : View) : Prop
    extends ChunkRegs s d i j y where
  pc : y.pc = chunkPc j
  copied : Transfer (large d i) (large s i) (4096*j) x.ram y.ram

variable {s d : Fin 16} {x y z : View} {i j : Nat}

theorem ChunkRegs.call (r : ChunkRegs s d i j y) (pc : y.pc = 0x20bd40) :
    Cert 3 y (Invoked 0x20bd4d (subpage d i j) (subpage s i j) y) := by
  have dst : bump (4096*j) + large d i = subpage d i j := BitVec.add_comm _ _
  apply Cert.atPc pc
  image_large_call [r.sp,r.src,r.dst,r.off,dst]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [r.sp]
  · simp
  · simp [subpage]
  · intro k hk free
    simp at free
    simp (disch := omega)
  · simp [r.sp]

theorem chunk_branch (hj : j < 512) :
    (if condHolds 2#4 (cmpSpec (bump (4096*j)) 0x1ff000#64)
      then 0x20bd40#64 else 0x20bd61#64) = chunkPc (j+1) := by
  change (if decide ((bump (4096*j)).toNat < 0x1ff000) then _ else _) = _
  unfold bump chunkPc
  rw [addr_nat (by omega)]
  simp only [decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

theorem chunk_next (j : Nat) : bump (4096*j) + 4096#64 = bump (4096*(j+1)) := by
  rw [Nat.mul_succ]
  exact bump_add _ _

theorem ChunkRegs.returned (r : ChunkRegs s d i j y)
    (post : Returned 0x20bd4d (subpage d i j) (subpage s i j) y z) :
    ChunkRegs s d i j z :=
  ⟨post.sp,(post.regs 5 (by decide) (by decide)).trans r.bp,
    (post.regs 3 (by decide) (by decide)).trans r.index,
    (post.regs 12 (by decide) (by decide)).trans r.off,
    (post.regs 13 (by decide) (by decide)).trans r.dst,
    (post.regs 14 (by decide) (by decide)).trans r.base,
    (post.regs 15 (by decide) (by decide)).trans r.src⟩

theorem ChunkRegs.tail (r : ChunkRegs s d i j y) (pc : y.pc = 0x20bd4d) (hj : j < 512)
    (moved : Transfer (large d i) (large s i) (4096*(j+1)) x.ram y.ram) :
    Cert 4 y (Chunks s d i x (j+1)) := by
  apply Cert.atPc pc
  image_large_cycle [r.off,chunk_next]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,chunk_branch hj,moved⟩
  all_goals simp [r.sp,r.bp,r.index,r.src,r.dst,r.base]

theorem Slice.prefix {a : Addr} {n k : Nat} (h : Slice s a n) (bound : k ≤ n) : Slice s a k :=
  ⟨h.lo,Nat.le_trans (Nat.add_le_add_left bound _) h.hi⟩

theorem Chunks.cycle (ne : s ≠ d) (src : Slice s (large s i) 0x200000)
    (dst : Slice d (large d i) 0x200000)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d)
    (hj : j < 512) (h : Chunks s d i x j y) :
    Track (fun _ => False) (journal d) 2584 y (Chunks s d i x (j+1)) := by
  have pc : y.pc = 0x20bd40 := h.pc.trans (by simp [chunkPc,Nat.ne_of_lt hj])
  have sa : Slice s (large s i) (4096*j) := ⟨src.lo,by have := src.hi; omega⟩
  have db : Slice d (large d i) (4096*j) := ⟨dst.lo,by have := dst.hi; omega⟩
  have ps := parent.frame (h.copied.source ne db)
  have pd := h.copied.backed sa parent child
  refine (Track.ofDirect (h.toChunkRegs.call pc)).bind (k := 2581) fun _ call => ?_
  refine (call.copy (by decide) (src.sub (4096*j) 4096 (by omega))
    (dst.sub (4096*j) 4096 (by omega)) ne ps pd).bind (k := 4) fun z post => ?_
  apply Track.ofDirect
  apply (h.toChunkRegs.returned post).tail post.pc hj
  rw [Nat.mul_succ]
  exact h.copied.append post.transfer ne (src.prefix (by omega)) (dst.prefix (by omega))

theorem copy_chunks (ne : s ≠ d) (hs : i < hugePages s) (hd : i < hugePages d)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d)
    (pc : x.pc = 0x20bd40) (r : ChunkRegs s d i 0 x) :
    Track (fun _ => False) (journal d) (2584*512) x (Chunks s d i x 512) :=
  Track.iterate (Chunks s d i x)
    (fun hj => Chunks.cycle ne (large_slice s hs) (large_slice d hd) parent child hj)
    (i := 0) 512 rfl ⟨r,pc,Transfer.empty _ _ _⟩

end Kernel.Proofs.Direct.UserImage
