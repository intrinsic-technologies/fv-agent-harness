import Kernel.Proofs.RoleLoaderMapSites
import Kernel.Proofs.RoleLoaderMapPages
import Kernel.Proofs.RoleLoaderStack

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure StackRegs (i : Fin 16) (s : Addr) (x : View) : Prop where
  sp : x.regs[4] = s+16
  bp : x.regs[5] = s+80
  bx : x.regs[3] = proc i

structure MapLoop (i : Fin 16) (s : Addr) (j : Nat) (x : View) : Prop
    extends StackRegs i s x where
  pc : x.pc = 0x201740
  cursor : x.regs[13] = stackPage j
  limit : x.regs[14] = 0x103feefff

structure StackCall (i : Fin 16) (s : Addr) (j : Nat) (ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x2053e0
  sp : x.regs[4] = s+8
  bp : x.regs[5] = s+80
  bx : x.regs[3] = proc i
  arg : x.regs[7] = proc i
  va : x.regs[6] = stackPage j
  fetch : memLoad x.ram (s+8) 64 = ret

def mapFirst (s info : Addr) (m : Ram) :=
  memStore (memStore m (s+24) info) (s+8) 0x201722#64

variable {i : Fin 16} {s info ret : Addr} {j : Nat} {x y z : View}

theorem StackRegs.push (h : StackRegs i s x) : x.regs[4]-8#64 = s+8#64 := by
  simp [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem first_page_call (pc : x.pc = 0x2016fd) (ok : x.regs[0] = 0)
    (regs : StackRegs i s x) (arg : x.regs[14] = info) (stack : CommitStack s) :
    Cert 8 x (fun y => StackCall i s 0 0x201722 y ∧ y.regs[14] = stackPage 0 ∧
      y.ram = mapFirst s info x.ram) := by
  have save : x.regs[5]+0xffffffffffffffc8#64 = s+24#64 := by
    simp [regs.bp,BitVec.add_assoc]
  have push := regs.push
  apply Cert.atPc pc
  loader_loaded [ok]
  wide_step ip201709
  · rw [save]; exact stack.scratch.safe.sub 24 8 (by decide)
  rw [save,arg]
  reg_step ip20170d with [ok]
  direct_step ip201717
  direct_step ip20171a
  direct_call ip20171d to 0x2053e0 return 0x201722
  · rw [push]; exact stack.scratch.pair.sub 8 8 (by decide)
  rw [push]
  apply Cert.done
  exact ⟨⟨rfl,by simp,by simpa using regs.bp,by simpa using regs.bx,
    by simpa using regs.bx,by simp [stackPage],word64_at _ _ _⟩,by simp [stackPage],rfl⟩

theorem StackCall.caller (c : StackCall i s j ret x)
    (low : 0x123fe40 ≤ s.toNat) (stack : CommitStack s) (target : ret.toNat < 2^30)
    (layout : UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked x.ram i) (hj : j < 256) :
    UserMap.MapCaller i (stackPage j) (s+8) ret x := by
  have := stack.hi
  have pos : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  exact ⟨⟨⟨c.va,c.sp,by omega,by omega,c.fetch,target,layout,tree⟩,c.pc,c.arg,by omega,back⟩,
    stack_small hj,stack_aligned hj⟩

theorem StackCall.restore (c : StackCall i s j ret x)
    (post : UserMap.MapPost i (stackPage j) (s+8) ret x y) : StackRegs i s y := by
  refine ⟨?_,(post.regs 5 (by decide) (by decide)).trans c.bp,
    (post.regs 3 (by decide) (by decide)).trans c.bx⟩
  simp [post.sp,BitVec.add_assoc]

theorem first_page_back (pc : x.pc = 0x201722) (ok : x.regs[0] = 0)
    (regs : StackRegs i s x) (base : x.regs[14] = stackPage 0) (stack : CommitStack s) :
    Cert 6 x (fun y => MapLoop i s 1 y ∧ y.ram = memStore x.ram (s+32) (stackPage 0)) := by
  have save : x.regs[5]+0xffffffffffffffd0#64 = s+32#64 := by
    simp [regs.bp,BitVec.add_assoc]
  have addr : x.regs[14] = 0x103ef0000#64 := base
  apply Cert.atPc pc
  loader_stack_mapped [ok]
  reg_step ip20172e with [addr]
  wide_step ip201735
  · rw [save]; exact stack.scratch.safe.sub 32 8 (by decide)
  rw [save,addr]
  reg_step ip201739 with [addr]
  apply Cert.done
  exact ⟨⟨⟨by simpa using regs.sp,by simpa using regs.bp,by simpa using regs.bx⟩,
    rfl,by simp [stackPage],by simp⟩,rfl⟩

theorem MapLoop.call (h : MapLoop i s j x) (hj : j < 256) (stack : CommitStack s) :
    Cert 6 x (fun y => StackCall i s j 0x201757 y ∧ y.regs[13] = stackPage j ∧
      y.regs[14] = 0x103feefff ∧ y.ram = memStore x.ram (s+8) 0x201757#64) := by
  have push := h.toStackRegs.push
  have limit : x.regs[14] = 0x103feefff#64 := h.limit
  have br : condHolds 7#4 (cmpSpec (stackPage j + 0xfffffffffffff000#64)
    0x103feefff#64) = false := stack_branch hj
  apply Cert.atPc h.pc
  loader_stack_test [h.cursor,limit]
  simp only [br,Bool.false_eq_true,ite_false]
  direct_step ip20174c
  direct_step ip20174f
  direct_call ip201752 to 0x2053e0 return 0x201757
  · rw [push]; exact stack.scratch.pair.sub 8 8 (by decide)
  rw [push]
  apply Cert.done
  exact ⟨⟨rfl,by simp,by simpa using h.bp,by simpa using h.bx,
    by simpa using h.bx,by simpa using h.cursor,word64_at _ _ _⟩,
    by simpa using h.cursor,by simpa using h.limit,rfl⟩

theorem page_back (pc : x.pc = 0x201757) (ok : x.regs[0] = 0)
    (regs : StackRegs i s x) (cursor : x.regs[13] = stackPage j)
    (limit : x.regs[14] = 0x103feefff) :
    Cert 3 x (fun y => MapLoop i s (j+1) y ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  loader_stack_back [cursor,ok,stack_next]
  apply Cert.done
  exact ⟨⟨⟨by simpa using regs.sp,by simpa using regs.bp,by simpa using regs.bx⟩,
    rfl,by simp,by simpa using limit⟩,rfl⟩

theorem MapLoop.exit (h : MapLoop i s 256 x) :
    Cert 3 x (fun y => y.pc = 0x201768 ∧ StackRegs i s y ∧ y.ram = x.ram) := by
  have limit : x.regs[14] = 0x103feefff#64 := h.limit
  have br : condHolds 7#4 (cmpSpec (stackPage 256 + 0xfffffffffffff000#64)
    0x103feefff#64) = true := stack_exit
  apply Cert.atPc h.pc
  loader_stack_test [h.cursor,limit]
  apply Cert.done
  exact ⟨by simp only [br,ite_true],
    ⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,rfl⟩

end Kernel.Proofs.Direct.RoleLoader
