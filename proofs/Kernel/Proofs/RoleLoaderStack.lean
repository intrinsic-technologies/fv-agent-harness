import Kernel.Proofs.RoleLoaderStackSites
import Kernel.Proofs.RoleLoaderReset
import Kernel.Proofs.UserCopyRunStack
import Kernel.Proofs.UserAllocRunBounds
import Kernel.Proofs.UserMapRunEntry

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem commit_pushes : UserCopy.SaveSites 0x2016d0 := by
  constructor <;> decide +kernel

theorem commit_pops : UserCopy.PopSites 0x201876 := by
  constructor <;> decide +kernel

theorem init_pushes : UserCopy.SaveSites 0x200de0 := by
  constructor <;> decide +kernel

structure CommitStack (s : Addr) : Prop where
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat + 96 ≤ 0x123fff8

variable {s ret : Addr} {x y z : View} {m : Ram} {i : Fin 16}

theorem boot_stack : CommitStack 0x123fef0 := ⟨by decide,by decide⟩
theorem exec_stack : CommitStack 0x123fe40 := ⟨by decide,by decide⟩

theorem CommitStack.scratch (h : CommitStack s) : Scratch s :=
  ⟨h.lo,by have := h.hi; omega⟩

theorem CommitStack.saved (h : CommitStack s) : Inside Workspace (s+40) 56 := by
  obtain ⟨lo,hi⟩ := h
  exact Inside.plus (a := s) (k := 40) (by omega) (by omega) fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)

theorem Breaks.brk (h : Breaks m i) : UserAlloc.BrkBounds m i :=
  ⟨h.lo,h.order,h.hi⟩

structure UnmapCall (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x205620
  rsp : y.regs[4] = s+8
  bp : y.regs[5] = s+80
  procArg : y.regs[7] = x.regs[7]
  bx : y.regs[3] = x.regs[7]
  info : y.regs[14] = x.regs[2]
  source : y.regs[15] = x.regs[6]
  mem : y.ram = memStore (UserCopy.saved (s+40) x) (s+8) 0x2016ef#64

theorem unmap_setup (h : UserCopy.Pushed 0x2016d0 (s+40) x y) (stack : CommitStack s) :
    Cert 5 y (UnmapCall s x) := by
  have pc : y.pc = 0x2016dd := h.pc
  have push : s+16#64-8#64 = s+8#64 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have safe : Inside Workspace (s+8#64) 8 := stack.scratch.pair.sub 8 8 (by decide)
  have arg : y.regs[7] = x.regs[7] := h.regs 7 (by decide) (by decide)
  have info : y.regs[2] = x.regs[2] := h.regs 2 (by decide) (by decide)
  have source : y.regs[6] = x.regs[6] := h.regs 6 (by decide) (by decide)
  apply Cert.atPc pc
  extra_step ip2016dd with [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  direct_step ip2016e1
  direct_step ip2016e4
  direct_step ip2016e7
  direct_call ip2016ea to 0x205620 return 0x2016ef
  · rw [push]; exact safe
  rw [push,h.mem]
  apply Cert.done
  refine ⟨rfl,by simp,?_,?_,?_,?_,?_,rfl⟩
  · simp [h.bp,BitVec.add_assoc]
  · simpa using arg
  · simpa using arg
  · simpa using info
  · simpa using source

theorem commit_entry (pc : x.pc = 0x2016d0) (sp : x.regs[4] = s+88)
    (stack : CommitStack s) : Cert 12 x (UnmapCall s x) := by
  have pos : x.regs[4] = s + 40 + 48 := by simp [sp,BitVec.add_assoc]
  exact (UserCopy.saveAt commit_pushes pc pos stack.saved).bind (m := 5) fun _ h => unmap_setup h stack

theorem UnmapCall.frame (h : UnmapCall s x y) (stack : CommitStack s) :
    Frame (fun p => ¬ Window s.toNat 96 p) x.ram y.ram := by
  have hi := stack.hi
  have a : (s+40).toNat = s.toNat + 40 := addr_sum _ 40 (by omega)
  have b : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
  rw [h.mem]
  refine Frame.afterWrite _ _ _ ((UserCopy.saved_frame stack.saved x).mono ?_) (by omega) ?_
  · intro p hp
    unfold Window at hp ⊢
    omega
  · intro p hp lo up
    unfold Window at hp
    omega

theorem UnmapCall.words (h : UnmapCall s x y) (stack : CommitStack s)
    (fetch : memLoad x.ram (s+88) 64 = ret) : UserCopy.Words (s+40) ret x y.ram := by
  have hi := stack.hi
  have a : (s+40).toNat = s.toNat + 40 := addr_sum _ 40 (by omega)
  have b : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
  have read : memLoad x.ram (s+40+48) 64 = ret := by simpa [BitVec.add_assoc] using fetch
  rw [h.mem]
  apply (UserCopy.saved_words stack.saved read).frame stack.saved
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo up
  unfold Window at hp
  omega

theorem UnmapCall.entry (h : UnmapCall s x y) (stack : CommitStack s)
    (arg : x.regs[7] = proc i) (layout : UserMap.LayoutWords x.ram) :
    UserMap.UnmapEntry i s y := by
  have lo := stack.lo
  have hi := stack.hi
  refine ⟨h.pc,h.rsp,h.procArg.trans arg,lo,by omega,?_⟩
  refine (layout.frame (n := y.ram) ((h.frame stack).mono ?_)).slot i
  intro p hp
  unfold UserMap.layoutArea Window at hp
  unfold Window
  omega

structure LoadCall (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x2062b0
  rsp : y.regs[4] = s+8
  procArg : y.regs[7] = x.regs[3]
  source : y.regs[6] = x.regs[15]
  info : y.regs[2] = x.regs[14]
  regs : KeepsRegs [2,4,6,7] x.regs y.regs
  mem : y.ram = memStore x.ram (s+8) 0x2016fd#64

theorem load_setup (pc : x.pc = 0x2016ef) (sp : x.regs[4] = s+16)
    (stack : CommitStack s) : Cert 4 x (LoadCall s x) := by
  have push : x.regs[4]-8#64 = s+8#64 := by
    simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have safe : Inside Workspace (s+8#64) 8 := stack.scratch.pair.sub 8 8 (by decide)
  apply Cert.atPc pc
  loader_load_setup [push]
  rw [push]
  apply Cert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  obtain ⟨a,b,c,d⟩ := keep
  simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

structure Released (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x201876
  sp : y.regs[4] = s+40
  value : y.regs[0] = x.regs[12]
  mem : y.ram = x.ram

structure CommitReturn (s ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+96
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  result : z.regs[0] = y.regs[12]
  mem : z.ram = y.ram

end Kernel.Proofs.Direct.RoleLoader
