import Kernel.Proofs.RoleLoaderName

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure NameLoop (r : Role) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x207000
  idx : y.regs[0] = bump i
  bound : y.regs[6] = 63
  src : y.regs[7] = r.argv0
  sp : y.regs[4] = 0x123ff40
  bx : y.regs[3] = x.regs[3]
  r14 : y.regs[14] = x.regs[14]
  mem : y.ram = memStore x.ram 0x123ff40 x.regs[5]

structure Measured (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x201643
  size : y.regs[0] = bump r.nameSize
  sp : y.regs[4] = 0x123ff50
  bp : y.regs[5] = x.regs[5]
  bx : y.regs[3] = x.regs[3]
  r14 : y.regs[14] = x.regs[14]
  mem : y.ram = memStore x.ram 0x123ff40 x.regs[5]

variable {r : Role} {x y z : View} {i : Nat}

theorem length_start (pc : x.pc = 0x206ff0) (sp : x.regs[4] = 0x123ff48)
    (src : x.regs[7] = r.argv0) (bound : x.regs[6] = 63) :
    Cert 6 x (NameLoop r x 0) := by
  apply Cert.atPc pc
  loader_strlen_start [sp,bound]
  apply Cert.done
  exact ⟨rfl,by simp [bump],by simpa using bound,by simpa using src,by simp,by simp,by simp,rfl⟩

theorem length_branch (hi : i < 7) :
    condHolds 5#4 (cmpSpec 63#64 (bump (i+1))) = true := by
  have ne : 63#64 ≠ bump (i+1) := by
    intro eq
    have num := congrArg BitVec.toNat eq
    rw [bump,addr_nat (n := i+1) (by omega)] at num
    change 63 = i+1 at num
    omega
  refine (neq_branch 63#64 (bump (i+1))).trans ?_
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

theorem NameLoop.step (s : NameLoop r x i y) (hi : i < r.nameSize) :
    Cert 5 y (NameLoop r x (i+1)) := by
  refine (name_check s.pc s.src s.idx (Nat.le_of_lt hi)).bind (m := 3) fun z checked => ?_
  obtain ⟨pc,regs,ram⟩ := checked
  rw [ite_eq_right (Nat.ne_of_lt hi)] at pc
  have idx : z.regs[0] = bump i := by rw [regs,s.idx]
  have bound : z.regs[6] = 63#64 := by rw [regs,s.bound]; rfl
  have less := length_branch (Nat.lt_of_lt_of_le hi r.short.2)
  apply Cert.atPc pc
  loader_strlen_next [idx,bound,bump_next]
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,ram.trans s.mem⟩
  · simp only [less,ite_true]; rfl
  · simp
  · simp [bound]
  · simp [regs,s.src]
  · simp [regs,s.sp]
  · simp [regs,s.bx]
  · simp [regs,s.r14]

theorem length_exit (s : NameLoop r x r.nameSize y)
    (ret : memLoad x.ram 0x123ff48 64 = 0x201643) : Cert 4 y (Measured r x) := by
  refine (name_check s.pc s.src s.idx (Nat.le_refl _)).bind (m := 2) fun z checked => ?_
  obtain ⟨pc,regs,ram⟩ := checked
  rw [ite_eq_left rfl] at pc
  have sp : z.regs[4] = 0x123ff40#64 := by rw [regs,s.sp]; rfl
  have mem : z.ram = memStore x.ram 0x123ff40 x.regs[5] := ram.trans s.mem
  have bp : memLoad z.ram 0x123ff40#64 64 = x.regs[5] := by rw [mem]; exact word64_at _ _ _
  have fetch : memLoad z.ram 0x123ff48#64 64 = 0x201643#64 := by
    rw [mem,read_past _ _ _ _ _ (by decide)]
    exact ret
  apply Cert.atPc pc
  direct_step ip207011
  · direct_guard [sp]
  direct_return ip207012 to 0x201643 with [sp,fetch]
  apply Cert.done
  refine ⟨rfl,?_,by simp [sp],?_,?_,?_,mem⟩
  · simp [regs,s.idx]
  · simp [sp,bp]
  · simp [regs,s.bx]
  · simp [regs,s.r14]

def nameCost (r : Role) := 6 + (5*r.nameSize+4)

theorem kstrnlen (pc : x.pc = 0x206ff0) (sp : x.regs[4] = 0x123ff48)
    (src : x.regs[7] = r.argv0) (bound : x.regs[6] = 63)
    (ret : memLoad x.ram 0x123ff48 64 = 0x201643) : Cert (nameCost r) x (Measured r x) := by
  refine (length_start pc sp src bound).bind (m := 5*r.nameSize+4) fun y start => ?_
  have scan := Cert.iterate (limit := r.nameSize) (cost := 5) (NameLoop r x)
    (fun hi s => s.step hi) r.nameSize (Nat.zero_add _) start
  exact scan.bind (m := 4) fun _ s => length_exit s ret

theorem Measured.frame (h : Measured r x y) :
    Frame (fun p => ¬ Window 0x123ff40 8 p) x.ram y.ram := by
  rw [h.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

end Kernel.Proofs.Direct.RoleLoader
