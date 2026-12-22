import Kernel.Proofs.Loop
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def outside (s d : Addr) (n : Nat) (p : Addr) :=
  ¬ Window d.toNat n p ∧ ¬ Window s.toNat 8 p

structure Returned (s ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+16
  bp : z.regs[5] = x.regs[5]
  regs : KeepsRegs [4,5] y.regs z.regs
  flags : z.flags = y.flags
  ram : z.ram = y.ram

variable {s ret d pc : Addr} {x y z : View} {n : Nat}

theorem Returned.kept {changes : List Nat} (r : Returned s ret x y z)
    (h : KeepsRegs (5 :: changes) x.regs y.regs) (sp : 4 ∈ changes) :
    KeepsRegs changes x.regs z.regs := by
  intro j hj keep
  by_cases bp : j = 5
  · subst j
    exact r.bp
  have ne : j ≠ 4 := fun e => keep (e.symm ▸ sp)
  exact (r.regs j hj (by simp [bp,ne])).trans (h j hj (by simp [bp,keep]))

theorem framed (stack : Inside Workspace s 16)
    (frame : Frame (fun p => ¬ Window d.toNat n p) (memStore x.ram s x.regs[5]) y.ram) :
    Frame (outside s d n) x.ram y.ram := by
  refine Frame.trans ?_ (frame.mono fun _ hp => hp.1)
  exact Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by have := stack.1; omega)
    fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem saved (sp : x.regs[4] = s+8) (stack : Inside Workspace s 16) :
    Inside Workspace (x.regs[4]-8) 8 := by
  rw [sp,BitVec.add_sub_cancel]
  exact ⟨by have := stack.1; omega,stack.2.1,fun p lo hi => stack.2.2 p lo (by omega)⟩

theorem restore (pop : Site pc (Form.pop 0x5d)) (back : Site (pc+1) Form.ret)
    (ip : y.pc = pc) (sp : y.regs[4] = s) (stack : Inside Workspace s 16)
    (target : ret.toNat < 2^30) (fetch : memLoad x.ram (s+8) 64 = ret)
    (sep : n ≠ 0 → Separate s 16 d n)
    (frame : Frame (fun p => ¬ Window d.toNat n p) (memStore x.ram s x.regs[5]) y.ram) :
    Cert 2 y (Returned s ret x y) := by
  have limit := stack.1
  have area : Inside (fun p => ¬ Window d.toNat n p) s 16 := by
    refine ⟨limit,stack.2.1,?_⟩
    intro p lo hi
    by_cases he : n = 0
    · unfold Window; omega
    have := (sep he).2.2
    unfold Window
    omega
  have first : Inside (fun p => ¬ Window d.toNat n p) s 8 :=
    ⟨by omega,area.2.1,fun p lo hi => area.2.2 p lo (by omega)⟩
  have old : memLoad y.ram s 64 = x.regs[5] := by
    rw [frame.load first,word64_at]
  have last : Inside (fun p => ¬ Window d.toNat n p) (s+8) 8 := area.sub 8 8 (by decide)
  have get : memLoad y.ram (s+8) 64 = ret := by
    rw [frame.load last,read_past _ _ _ _ _ ?_,fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have top : Inside Inputs s 8 :=
    ⟨by omega,stack.2.1,fun p lo hi => .inl (stack.2.2 p lo (by omega))⟩
  have next : Inside Inputs (s+8) 8 :=
    (stack.sub 8 8 (by decide)).mono fun _ => .inl
  apply Cert.atPc ip
  direct_step pop
  · rw [sp]; exact top
  refine Cert.retTo back ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using next
  · simpa [View.sp,View.reg,sp] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,rfl⟩
  · simp [View.put,View.sp,View.reg,sp,BitVec.add_assoc]
  · simp [View.put,sp,old]
  · intro j hj free
    simp at free
    simp [View.put,Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.HighCopy
