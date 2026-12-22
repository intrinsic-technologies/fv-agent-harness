import Kernel.Proofs.FsRecoveryForkSites
import Kernel.Proofs.FsRecoveryForkRead
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FsRecovery.Fork

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

local notation "lm" => KernelLinkMap.pinned
variable {x y : View} {p c : Fin 16} {d : Fin 32}

structure Entered (x y : View) : Prop where
  pc : y.pc = 0x208626
  index : y.regs[0] = 0
  stack : y.regs[4] = 0x123fee0
  bp : y.regs[5] = 0x123fee0
  regs : KeepsRegs [0,4,5] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fee0 x.regs[5]

theorem enter (pc : x.pc = 0x208620) (sp : x.regs[4] = 0x123fee8) :
    Cert 3 x (Entered x) := by
  apply Cert.atPc pc
  direct_step ip208620
  · direct_guard [sp]
  direct_step ip208621
  direct_step ip208624
  apply Cert.done
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Form.xor_self]
  · simp [sp]
  · simp [sp]
  · intro j hj free
    simp at free
    obtain ⟨a,b,c⟩ := free
    simp [Ne.symm a, Ne.symm b, Ne.symm c]
  · rw [sp]; rfl

def head (n : Nat) : Addr := if n = 32 then 0x208678 else 0x208644

structure Advanced (x : View) (n : Nat) (y : View) : Prop where
  pc : y.pc = head (n+1)
  index : y.regs[0] = Direct.bump (n+1)
  regs : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem branch (d : Fin 32) :
    (if condHolds 4 (cmpSpec (Direct.bump (d.val+1)) 32#64)
      then (0x208678 : Addr) else 0x208644) = head (d.val+1) := by
  have aux (f : StatusFlags) :
      (if condHolds 4 f then (0x208678 : Addr) else 0x208644) =
      (if condHolds 5 f then (0x208644 : Addr) else 0x208678) := by
    change (if f.ZF then _ else _) = (if !f.ZF then _ else _)
    cases f.ZF <;> rfl
  rw [aux]
  exact bump_branch (limit := 32) _ d.isLt (by decide) _ _

theorem advance (pc : x.pc = 0x20863b) (index : x.regs[0] = Direct.bump d.val) :
    Cert 3 x (Advanced x d.val) := by
  apply Cert.atPc pc
  reg_step ip20863b with [index,bump_next]
  direct_step ip20863e
  direct_jcc ip208642 to 0x208678 else 0x208644
  apply Cert.done
  refine ⟨branch d, ?_, ?_, rfl⟩
  · simp
  · intro j hj free
    have ne : 0 ≠ j := fun h => free (by simp [h])
    simp [ne]

theorem slot (i : Fin 16) (fd : Fin 32) : Inside Workspace (fdAddr lm i fd) 4 := by
  unfold Inside
  rw [descriptor_nat]
  have := i.isLt
  have := fd.isLt
  exact ⟨by omega, by omega, fun _ _ _ => .inl (by omega)⟩

structure Copied (x : View) (p c : Fin 16) (d : Fin 32) (y : View) : Prop where
  pc : y.pc = 0x20865c
  regs : KeepsRegs [1] x.regs y.regs
  ram : y.ram = memStore x.ram (fdAddr lm c d) (entry x.ram p d)

theorem copy (pc : x.pc = 0x20864e) (index : x.regs[0] = BitVec.ofNat 64 d.val)
    (src : x.regs[6] = proc lm p) (dst : x.regs[7] = proc lm c) :
    Cert 2 x (Copied x p c d) := by
  have read : Inside Inputs (fdAddr lm p d) 4 := (slot p d).mono fun _ => .inl
  have write := slot c d
  rw [descriptor_addr] at read write
  apply Cert.atPc pc
  direct_step ip20864e
  · simp only [src,index]; exact read
  direct_step ip208655
  · simp only [dst,index]; exact write
  apply Cert.done
  refine ⟨rfl, ?_, ?_⟩
  · intro j hj free
    have ne : 1 ≠ j := fun h => free (by simp [h])
    simp [ne]
  · simp [src,dst,index,entry,descriptor_addr]

structure Returned (x : View) (bp : Addr) (y : View) : Prop where
  pc : y.pc = 0x2015b7
  sp : y.regs[4] = 0x123fef0
  saved : y.regs[5] = bp
  regs : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = x.ram

theorem leave {bp : Addr} (pc : x.pc = 0x208678) (sp : x.regs[4] = 0x123fee0)
    (old : memLoad x.ram 0x123fee0 64 = bp)
    (ret : memLoad x.ram 0x123fee8 64 = 0x2015b7) :
    Cert 2 x (Returned x bp) := by
  apply Cert.atPc pc
  direct_step ip208678
  · direct_guard [sp]
  refine Cert.retTo ip208679 0x2015b7 (by decide) rfl ?_ ?_ ?_
  · simp [View.sp,View.reg,sp]
    direct_bounds
  · simpa [View.sp,View.reg,sp] using ret
  apply Cert.done
  refine ⟨rfl, ?_, ?_, ?_, rfl⟩
  · simp [View.put,View.sp,View.reg,sp]
  · simp [View.put,sp]
    exact old
  · intro j hj free
    simp at free
    obtain ⟨a,b⟩ := free
    simp [View.put,Ne.symm a,Ne.symm b]

end Kernel.Proofs.Direct.FsRecovery.Fork
