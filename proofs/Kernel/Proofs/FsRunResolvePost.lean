import Kernel.Proofs.FsRunResolveInvalid
import Kernel.Proofs.FsRunRecords

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World

structure Outputs (x : View) (s : Addr) : Prop where
  dirLo : s.toNat+192 ≤ x.regs[1].toNat
  dirHi : x.regs[1].toNat+4 ≤ 0x123fff8
  inoLo : s.toNat+192 ≤ x.regs[8].toNat
  inoHi : x.regs[8].toNat+4 ≤ 0x123fff8
  apart : Separate x.regs[1] 4 x.regs[8] 4

def outside (x : View) (s p : Addr) : Prop :=
  scratchSafe x s p ∧ ¬ Window x.regs[1].toNat 4 p ∧ ¬ Window x.regs[8].toNat 4 p

structure Success (x : View) (m : Ram) : Prop where
  dir : (memLoad m x.regs[1] 32).toNat < 256
  ino : (memLoad m x.regs[8] 32).toNat < 256 ∨ memLoad m x.regs[8] 32 = 0xffffffff
  parent : memLoad m x.regs[9] 8 ≠ 0 → memLoad m x.regs[8] 32 ≠ 0xffffffff →
    inoParent m (memLoad m x.regs[8] 32).toNat = memLoad m x.regs[1] 32

structure Post (x : View) (s ret : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+192
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  nonblocking : z.regs[0] ≠ 0x4000000000000000
  frame : Frame (outside x s) x.ram z.ram
  success : z.regs[0] = 0 → Success x z.ram

variable {x y z : View} {s ret v : Addr} {w : InitialWorld}

theorem Outputs.dir (o : Outputs x s) (st : Stack s) : Inside Workspace x.regs[1] 4 := by
  have lo := st.lo
  have low := o.dirLo
  have hi := o.dirHi
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Outputs.ino (o : Outputs x s) (st : Stack s) : Inside Workspace x.regs[8] 4 := by
  have lo := st.lo
  have low := o.inoLo
  have hi := o.inoHi
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Post.records (post : Post x s ret z) (st : Stack s) (out : Outputs x s)
    (buf : Buffer x.regs[2]) (name : NameBuf x.regs[9]) : Frame Records x.ram z.ram := by
  have lo := st.lo
  have dir := out.dirLo
  have ino := out.inoLo
  have source := buf.1
  have dest := name.1
  apply post.frame.mono
  intro p hp
  unfold Records at hp
  unfold outside scratchSafe OutsideCopy Window
  omega

theorem Back.error (back : Back x s ret v z) (nz : v ≠ 0) (nb : v ≠ 0x4000000000000000)
    (fr : Frame (scratchSafe x s) x.ram z.ram) : Post x s ret z := by
  refine ⟨back.pc,back.sp,back.bx,back.bp,back.r12,back.r13,back.r14,back.r15,
    ?_,fr.mono fun _ hp => hp.1,?_⟩
  · rw [back.ax]; exact nb
  · rw [back.ax]; exact fun eq => (nz eq).elim

theorem Copied.error_post (c : Copied x s ret y) (st : Stack s) (low : ret.toNat < 2^30)
    (bad : Failed y.regs[0]) : Cert 10 y (Post x s ret) := by
  refine (c.failed st low bad).weaken ?_
  rintro z ⟨r,code,nb,fr⟩
  have back : Back x s ret z.regs[0] z :=
    ⟨r.pc,r.sp,rfl,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15⟩
  exact back.error (by rcases code with h|h <;> rw [h] <;> decide) nb
    (fr.mono fun _ hp => hp.1)

theorem Copied.empty_post (c : Copied x s ret y) (st : Stack s) (low : ret.toNat < 2^30)
    (buf : Buffer x.regs[2]) (ax : y.regs[0] = bump 0)
    (nul : Terminated y.ram x.regs[2] 0) : Cert 14 y (Post x s ret) := by
  refine (c.empty st low buf ax nul).weaken fun z r => ?_
  have back : Back x s ret 0xfffffffffffffffe z :=
    ⟨r.pc,r.sp,r.ax,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15⟩
  exact back.error (by decide) (by decide) (r.frame.mono fun _ hp => hp.1)

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
