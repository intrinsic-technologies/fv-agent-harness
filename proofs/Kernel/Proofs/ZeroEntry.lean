import Kernel.Proofs.ZeroCycle

namespace Kernel.Proofs.Direct.ZeroPage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

structure Entered (x : View) (a : Addr) (y : View) : Prop where
  pc : y.pc = 0x206f70
  ptr : y.regs[0] = a
  index : y.regs[1] = 0
  stack : y.regs[4] = x.regs[4]-8
  frame : y.regs[5] = x.regs[4]-8
  regs : KeepsRegs [0,1,4,5] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  ram : y.ram = memStore x.ram (x.regs[4]-8) x.regs[5]

theorem entry {a : Addr} {x : View} (pc : x.pc = 0x206f40) (arg : x.regs[7] = a)
    (safe : Inside Workspace a 4096) (stack : Inside Workspace (x.regs[4]-8) 8) :
    Cert 10 x (Entered x a) := by
  have low : a.toNat < 2^32 := by have := safe.1; omega
  have choose : a >>> 32 = 0 := Form.high_zero _ low
  apply Cert.atPc pc
  zero_entry [arg,choose]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp; rfl
  · simp [Form.xor_self]
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  · exact ⟨_,rfl⟩

theorem Entered.start {x y : View} {a : Addr} (h : Entered x a y) :
    Loop a y 0 y :=
  ⟨h.pc,h.ptr,h.index,KeepsRegs.refl _ _,⟨StatusFlags.ofRFLAGS y.flags,
    (StatusFlags.store_ofRFLAGS _).symm⟩,fun he => by contradiction,
    fun _ hi => by omega,Frame.refl _⟩

theorem clear {x y : View} {a : Addr} (h : Entered x a y) (safe : Inside Workspace a 4096) :
    Cert (4*512) y (Loop a y 512) :=
  Cert.iterate (Loop a y) (fun hi => cycle safe hi) 512 rfl h.start

end Kernel.Proofs.Direct.ZeroPage
