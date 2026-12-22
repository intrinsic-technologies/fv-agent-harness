import Kernel.Proofs.PrepParamsFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Bank (m : Ram) := Backed m ⟨0x100000,0x3ff00000⟩

structure Entry (w : InitialWorld) (l : Loader) (e : PlatformEnv) (x : View) : Prop where
  pc : x.pc = 0x20a93d
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  cmd : x.regs[3] = l.cmd
  bank : Bank x.ram
  code : Immutable x.ram
  valid : l.Valid w e x.ram
  seed : e.bootSeed.size = 32

structure Post (w : InitialWorld) (l : Loader) (e : PlatformEnv) (x y : View) : Prop where
  pc : y.pc = 0x20a984
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  cmd : y.regs[3] = l.cmd
  len : y.regs[14] = bump l.command.size
  count : y.regs[12] = x.regs[12]
  info : y.regs[15] = x.regs[15]
  other : y.regs[13] = x.regs[13]
  bank : Bank y.ram
  code : Immutable y.ram
  valid : l.Valid w e y.ram
  writes : Writes 0x123fef0 x.ram y.ram
  result : Result e y.ram

structure LengthLoop (l : Loader) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x207000
  idx : y.regs[0] = bump i
  bound : y.regs[6] = 256
  src : y.regs[7] = l.cmd
  sp : y.regs[4] = 0x123fee0
  keep : KeepsRegs [0,4,5,6,7] x.regs y.regs
  mem : y.ram = lengthStack x.ram

structure Measured (l : Loader) (x y : View) : Prop where
  pc : y.pc = 0x20a954
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  cmd : y.regs[3] = l.cmd
  len : y.regs[14] = bump l.command.size
  keep : KeepsRegs [0,4,5,6,7,14] x.regs y.regs
  mem : y.ram = lengthStack x.ram

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {i : Nat}

theorem Entry.length_valid (h : Entry w l e x) (s : LengthLoop l x i y) :
    l.Valid w e y.ram :=
  s.mem.symm ▸ (length_slots x.ram).1.valid h.valid

theorem Entry.before_end (h : Entry w l e x) (s : LengthLoop l x i y) (lt : i < l.command.size) :
    condHolds 4 (cmpSpec (memLoad y.ram (l.cmd + bump i) 8) 0) = false ∧
    condHolds 5 (cmpSpec 256#64 (bump i + 1#64)) = true := by
  have small := h.valid.commandLine.2.1
  obtain ⟨c,read,nz⟩ := command_char (h.length_valid s) lt
  have diff : c.toBitVec ≠ 0 := fun eq => nz (UInt8.toBitVec_inj.mp eq)
  have bound : 256#64 ≠ bump (i+1) := by
    intro eq
    have num := congrArg BitVec.toNat eq
    rw [bump,addr_nat (n := i+1) (by omega)] at num
    change 256 = i + 1 at num
    omega
  rw [show memLoad y.ram (l.cmd + bump i) 8 = c.toBitVec from byte_load read,
    cmp_je,beq_eq_false_iff_ne.mpr diff,bump_next,neq_branch,beq_eq_false_iff_ne.mpr bound]
  exact ⟨rfl,rfl⟩

theorem Entry.at_end (h : Entry w l e x) (s : LengthLoop l x l.command.size y) :
    condHolds 4 (cmpSpec (memLoad y.ram (l.cmd + bump l.command.size) 8) 0) = true := by
  have last : memLoad y.ram (l.cmd + bump l.command.size) 8 = 0 :=
    byte_load (command_end (h.length_valid s))
  rw [last,cmp_je]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem LengthLoop.next (s : LengthLoop l x i y) (flags : Addr) :
    LengthLoop l x (i+1) ⟨0x207000,Vector.set y.regs 0 (bump i + 1#64),flags,y.ram⟩ := by
  refine ⟨rfl,by simp [bump_next],by simp [s.bound],by simp [s.src],by simp [s.sp],?_,s.mem⟩
  intro j hj keep
  have ne : 0 ≠ j := by intro eq; exact keep (by simp [eq])
  simpa only [Vector.getElem_set,ne,ite_false] using s.keep j hj keep

theorem LengthLoop.returned (h : Entry w l e x) (s : LengthLoop l x l.command.size y)
    (flags : Addr) (rax : Addr) :
    Measured l x ⟨0x20a954,
      Vector.set (Vector.set (Vector.set (Vector.set (Vector.set y.regs 4 0x123fee8)
        5 0x123fff0) 4 0x123fef0) 14 y.regs[0]) 0 rax,
      flags,y.ram⟩ := by
  have cmd := (s.keep 3 (by decide) (by decide)).trans h.cmd
  refine ⟨rfl,by simp,by simp,by simp [cmd],by simp [s.idx],?_,s.mem⟩
  intro j hj keep
  simp at keep
  obtain ⟨na,ns,nb,n6,n7,n14⟩ := keep
  simp [Ne.symm na,Ne.symm ns,Ne.symm nb,Ne.symm n14]
  exact s.keep j hj (by simp [na,ns,nb,n6,n7])

end Kernel.Proofs.Direct.PrepParams
