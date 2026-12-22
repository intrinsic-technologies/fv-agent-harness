import Kernel.Proofs.FsRunReadGuards
import Kernel.Proofs.HighCopyZeroCalls

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {s d ret : Addr} {i k n : Nat} {m r : Ram}

def chunkFrame (s d : Addr) (k n : Nat) :=
  Direct.HighCopy.offCall s (d+bump k) n

def chunkBytes (x : View) (i k n : Nat) (d : Addr) (r : Ram) :=
  ∀ j, j < n → peek r (d+bump k + bump j) = some (fileByte x.ram i (pos x k+j))

theorem position_in_block (more : k < length x i) {j : Nat} (hj : j < part x i k) :
    (pos x k+j)/4096 = pos x k/4096 ∧
    (pos x k+j)%4096 = pos x k%4096+j := by
  have := (part_bounds more).2.1
  omega

theorem file_chunk (more : k < length x i) {j : Nat} (hj : j < part x i k) :
    fileByte x.ram i (pos x k+j) =
      if block x i k = 0 then 0 else
        (peek x.ram (blockPa (block x i k)+bump (pos x k%4096)+bump j)).getD 0 := by
  obtain ⟨idx,shift⟩ := position_in_block more hj
  unfold fileByte block
  rw [idx,shift,BitVec.add_assoc,bump_add]

theorem Words.after_chunk (w : Words x s ret m) (st : Stack s) (dst : Destination x i s d)
    (fit : k+n ≤ length x i) (fr : Frame (chunkFrame s d k n) m r) :
    Words x s ret r := by
  obtain ⟨_,limit,disj⟩ := dst.separate
  have cap := dst.area.hi
  have add : (d+bump k).toNat = d.toNat+k := addr_sum d k (by omega)
  apply w.frame st
  apply fr.mono
  intro p hp
  unfold Window at hp
  unfold chunkFrame Direct.HighCopy.offCall Window
  omega

theorem Data.append (prior : Data x i s d k m) (dst : Destination x i s d)
    (fit : k+n ≤ length x i) (fr : Frame (chunkFrame s d k n) m r)
    (new : chunkBytes x i k n d r)
    (keep : ∀ p, (peek x.ram p).isSome → (peek r p).isSome) :
    Data x i s d (k+n) r := by
  obtain ⟨_,limit,disj⟩ := dst.separate
  have cap := dst.area.hi
  have add : (d+bump k).toNat = d.toNat+k := addr_sum d k (by omega)
  refine ⟨?_,?_,keep⟩
  · intro j hj
    by_cases old : j < k
    · refine (fr _ ?_).trans (prior.copied j old)
      have addr : (d+bump j).toNat = d.toNat+j := addr_sum d j (by omega)
      unfold chunkFrame Direct.HighCopy.offCall Window
      omega
    · have h := new (j-k) (by omega)
      rw [BitVec.add_assoc,bump_add,show k+(j-k) = j by omega,
        show pos x k + (j-k) = x.regs[6].toNat+j by unfold pos; omega] at h
      exact h
  · refine Frame.trans (prior.frame.mono ?_) (fr.mono ?_)
    · intro p hp
      unfold outside Window at hp ⊢
      omega
    · intro p hp
      unfold outside Window at hp
      unfold chunkFrame Direct.HighCopy.offCall Window
      omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
