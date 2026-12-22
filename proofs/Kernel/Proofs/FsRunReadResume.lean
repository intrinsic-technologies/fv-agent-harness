import Kernel.Proofs.FsRunReadBytes

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World

structure Moved (x : View) (i : Nat) (s ret d : Addr) (k : Nat) (pc : Addr) (z : View) : Prop
    extends Work x i s ret d (k + part x i k) z where
  ip : z.pc = pc
  more : k < length x i
  off : z.regs[15] = x.regs[6]
  done : z.regs[14] = bump k
  bytes : z.regs[12] = bump (part x i k)

variable {x y u z : View} {s d ret pc src ra : Addr} {i k : Nat} {w : InitialWorld}

theorem Called.complete (c : Called x i k s y pc src ra u) (h : Located x i s ret d k y)
    (st : Stack s) (dst : Destination x i s d) (next : z.pc = ra) (sp : z.regs[4] = s+16)
    (regs : KeepsRegs [0,1,4,7] u.regs z.regs)
    (fr : Frame (Direct.HighCopy.outside s (d+bump k) (part x i k)) u.ram z.ram)
    (keep : ∀ p, (peek u.ram p).isSome → (peek z.ram p).isSome)
    (data : chunkBytes x i k (part x i k) d z.ram) : Moved x i s ret d k ra z := by
  have moved : KeepsRegs [0,1,2,4,6,7] y.regs z.regs :=
    (c.regs.mono (by intro j hj; simp at hj ⊢; omega)).trans
      (regs.mono (by intro j hj; simp at hj ⊢; omega))
  have fit := (part_bounds h.more).2.2
  have saved := c.frame st fr
  refine ⟨⟨sp,?_,?_,?_,h.rest.trans (moved.mono ?_),h.words.after_chunk st dst fit saved,
    h.data.append dst fit saved data (fun p hp => keep p (c.keep h p hp))⟩,
    next,h.more,?_,?_,?_⟩
  · exact (moved 5 (by decide) (by decide)).trans h.bp
  · exact (moved 3 (by decide) (by decide)).trans h.count
  · exact (moved 13 (by decide) (by decide)).trans h.base
  · intro j hj; simp [changes] at hj ⊢; omega
  · exact (moved 15 (by decide) (by decide)).trans h.off
  · exact (moved 14 (by decide) (by decide)).trans h.done
  · exact (moved 12 (by decide) (by decide)).trans h.bytes

theorem copy_step (st : Stack s) (h : Located x i s ret d k y) (dst : Destination x i s d)
    (base : poolBase x.ram = 0x100000000) (nz : block x i k ≠ 0)
    (span : PoolSpan w (virtual x i k) (physical x i k) (part x i k))
    (pool : Direct.HighCopy.PoolBacked x.ram) :
    HighCert.Cert (12 + Direct.HighCopy.cost (part x i k)) y (Moved x i s ret d k 0x203403) := by
  refine (HighCert.Cert.ofDirect (copy_call st h dst base nz)).bind fun u c => ?_
  refine (read_copy (c.copy st) dst (part_bounds h.more).2.2 span pool (c.keep h)).weaken ?_
  intro z cp
  exact c.complete h st dst cp.pc cp.sp cp.regs cp.frame cp.keep
    (copied_bytes c h st dst span nz cp.copied)

theorem fill_return (h : Moved x i s ret d k 0x20344d z) :
    Cert 1 z (Moved x i s ret d k 0x203403) := by
  refine Cert.jump ip20344d 0x203403 (by decide +kernel) (by decide) h.ip ?_
  exact .done ⟨⟨h.sp,h.bp,h.count,h.base,h.rest,h.words,h.data⟩,rfl,h.more,h.off,h.done,h.bytes⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
