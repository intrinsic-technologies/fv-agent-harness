import Kernel.Proofs.FsRunReadGuards

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Called (x : View) (i k : Nat) (s : Addr) (y : View) (pc src ra : Addr)
    (z : View) : Prop where
  pc_eq : z.pc = pc
  sp : z.regs[4] = s+8
  srcReg : z.regs[6] = src
  dstReg : z.regs[7] = x.regs[2] + bump k
  nReg : z.regs[2] = bump (part x i k)
  regs : KeepsRegs [1,2,4,6] y.regs z.regs
  ram : z.ram = memStore y.ram (s+8) ra

variable {x y u z : View} {i k : Nat} {s d ret pc src ra target : Addr}

theorem Stack.inner (h : Stack s) : Inside Workspace s 16 :=
  ⟨by have := h.hi; omega,h.area.2.1,fun p lo hi => h.area.2.2 p lo (by omega)⟩

theorem call_inner {disp : BitVec 32} (site : Site pc (Form.call disp))
    (jump : pc+5+disp.signExtend 64 = target) (next : pc+5 = ra)
    (low : target.toNat < 2^30) (st : Stack s)
    (h : Located x i s ret d k y) (r : Prepared x i k y pc src u) :
    Cert 1 u (Called x i k s y target src ra) := by
  have off : u.sp-8 = s+8 := by
    change u.regs[4] - 8 = _
    rw [r.regs 4 (by decide) (by decide),h.sp,show s+16 = s+8+8 by
      rw [BitVec.add_assoc]; rfl,BitVec.add_sub_cancel]
  refine Cert.call site target ra jump next low r.pc_eq ?_ ?_
  · rw [off]; exact st.inner.sub 8 8 (by decide)
  rw [off]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [View.put]
  · simpa [View.put] using r.srcReg
  · simpa [View.put] using r.dstReg
  · simpa [View.put] using r.nReg
  · intro j hj free
    simp at free
    have ne : 4 ≠ j := by omega
    simpa [View.put,ne] using r.regs j hj (by simp; omega)
  · rw [r.ram]

theorem copy_call (st : Stack s) (h : Located x i s ret d k y)
    (dst : Destination x i s d) (base : poolBase x.ram = 0x100000000)
    (nz : block x i k ≠ 0) :
    Cert 12 y (Called x i k s y 0x206e60 (virtual x i k) 0x203403) :=
  (allocated h st dst base nz).bind (m := 1) fun _ r =>
    call_inner ip2033fe (by decide +kernel) rfl (by decide) st h r

theorem fill_call (st : Stack s) (h : Located x i s ret d k y) (zero : block x i k = 0) :
    Cert 3 y (Called x i k s y 0x206ef0 0 0x20344d) :=
  (hole h zero).bind (m := 1) fun _ r =>
    call_inner ip203448 (by decide +kernel) rfl (by decide) st h r

theorem Called.fetch (h : Called x i k s y pc src ra z) : memLoad z.ram (s+8) 64 = ra := by
  rw [h.ram,word64_at]

theorem Called.keep (h : Called x i k s y pc src ra z) (l : Located x i s ret d k y)
    (p : Addr) (hp : (peek x.ram p).isSome) : (peek z.ram p).isSome := by
  rw [h.ram]
  exact memStore_isSome _ _ _ _ (l.data.keep p hp)

theorem Called.copy (h : Called x i k s y 0x206e60 (virtual x i k) 0x203403 z)
    (st : Stack s) :
    HighCopy.Args s 0x203403 (x.regs[2]+bump k) (virtual x i k) (part x i k) z :=
  ⟨h.pc_eq,h.sp,h.dstReg,h.srcReg,h.nReg,st.inner,by decide,h.fetch⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
