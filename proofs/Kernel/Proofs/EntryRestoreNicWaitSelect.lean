import Kernel.Proofs.EntryRestoreNicWaitEntry
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.EntryRestore.Nic.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y z : View} {r : Regs} {v : BitVec 32}

theorem equal32 (a b : BitVec 32) : condHolds 4#4 (cmpSpec a b) = (a == b) :=
  PrepParams.cmp_je _ _

theorem sentinel (pc : x.pc = 0x209cea) :
    GuardCert 2 x (fun y =>
      y.pc = (if x.regs[1].setWidth 32 = 0xffffffff then 0x209d10 else 0x209cef) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  guard_step ip209cea with []
  refine GuardCert.jcc ip209ced 0x209d10 0x209cef (by decide +kernel) rfl
    (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp [equal32]

theorem andValue (af : Bool) (a b : BitVec 32) : (andSpec af a b).1 = a &&& b := rfl

theorem compare (hs : Slot s) (pc : x.pc = 0x209cef) (bp : x.regs[5] = s-8)
    (saved : Saved s ret r x.ram) :
    GuardCert 3 x (fun y =>
      y.pc = (if x.regs[1].setWidth 32 &&& r[7].setWidth 32 = r[6].setWidth 32
        then 0x209cf7 else 0x209d20) ∧ KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  have md : x.regs[5] + (0xd4#8).signExtend 64 = s-52 := by
    rw [bp]; rcases hs with rfl | rfl <;> decide
  have wd : x.regs[5] + (0xd0#8).signExtend 64 = s-56 := by
    rw [bp]; rcases hs with rfl | rfl <;> decide
  apply GuardCert.atPc pc
  refine GuardCert.issue ip209cef rfl ?_ (fun _ => .nil) (fun q => ?_)
  · change Inside Inputs (x.regs[5] + (0xd4#8).signExtend 64) 4
    rw [md]
    rcases hs with rfl | rfl <;> direct_guard []
  let out := andSpec (oracleBit (oracleSkip q.oracle 464)) (x.regs[1].setWidth 32)
    (memLoad x.ram (x.regs[5] + (0xd4#8).signExtend 64) 32)
  change GuardCert 2 ⟨0x209cf2,x.put 1 (out.1.setWidth 64),out.2.store x.flags,x.ram⟩ _
  have eq : out.1 = x.regs[1].setWidth 32 &&& r[7].setWidth 32 := by
    unfold out
    rw [md,saved.mask,andValue]
  refine GuardCert.issue ip209cf2 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs ((x.put 1 (out.1.setWidth 64))[5] + (0xd0#8).signExtend 64) 4
    rw [show (x.put 1 (out.1.setWidth 64))[5] = x.regs[5] by simp [View.put],wd]
    rcases hs with rfl | rfl <;> direct_guard []
  let regs := x.put 1 (out.1.setWidth 64)
  change GuardCert 1 ⟨0x209cf5,regs,(cmpSpec (regs[1].setWidth 32)
      (memLoad x.ram (regs[5] + (0xd0#8).signExtend 64) 32)).store (out.2.store x.flags),x.ram⟩ _
  refine GuardCert.jcc ip209cf5 0x209d20 0x209cf7 (by decide +kernel) rfl
    (by decide) rfl (.done ⟨?_,?_,rfl⟩)
  · have lo : regs[1].setWidth 32 = out.1 := by simp [regs,View.put]
    have addr : regs[5] + (0xd0#8).signExtend 64 = s-56 := by simpa [regs,View.put] using wd
    simp only [StatusFlags.ofRFLAGS_store,lo,eq,addr,saved.want,neq_branch]
    simp
  · intro j hj keep
    simp at keep
    simp [regs,View.put,Ne.symm keep]

structure Selected (v : BitVec 32) (x y : View) : Prop where
  pc : y.pc = 0x209d52
  cx : y.regs[1] = 1
  code : y.regs[12] = v.setWidth 64
  keep : KeepsRegs [0,1,12] x.regs y.regs
  ram : y.ram = x.ram

theorem zeroAL (af : Bool) : condHolds 5 (testSpec af 0#8 0#8) = false := rfl

theorem failed (pc : x.pc = 0x209d10) : GuardCert 6 x (Selected 0 x) := by
  apply GuardCert.atPc pc
  guard_step ip209d10 with []
  guard_step ip209d12 with []
  guard_step ip209d17 with [PrepCert.Form.xor32X]
  guard_step ip209d1a with [PrepCert.Form.testBytes]
  refine GuardCert.jcc ip209d1c 0x209d3d 0x209d1e (by decide +kernel) rfl
    (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,zeroAL,Bool.false_eq_true,ite_false]
  refine GuardCert.issue ip209d1e rfl (by change (0x209d52#64).toNat < 2^30; decide) (fun _ => .nil) (fun _ => .done ?_)
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [Form.jmp8,Form.jump,Effect.apply]
  · simp [Form.jmp8,Form.jump,Effect.apply]
  · intro j hj keep
    simp at keep
    simp [Form.jmp8,Form.jump,Effect.apply,Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem matched (pc : x.pc = 0x209cf7) : GuardCert 6 x (Selected 1 x) := by
  apply GuardCert.atPc pc
  guard_step ip209cf7 with []
  guard_step ip209cfc with []
  guard_step ip209cfe with [Form.imm32X]
  guard_step ip209d04 with [PrepCert.Form.testBytes]
  refine GuardCert.jcc ip209d06 0x209d3d 0x209d08 (by decide +kernel) rfl
    (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,zeroAL,Bool.false_eq_true,ite_false]
  refine GuardCert.issue ip209d08 rfl (by change (0x209d52#64).toNat < 2^30; decide) (fun _ => .nil) (fun _ => .done ?_)
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [Form.jmp8,Form.jump,Effect.apply]
  · simp [Form.jmp8,Form.jump,Effect.apply]
  · intro j hj keep
    simp at keep
    simp [Form.jmp8,Form.jump,Effect.apply,Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem answer (h : Selected v x y) :
    GuardCert 4 y (fun z => z.pc = 0x209d5e ∧ z.regs[0] = v.setWidth 64 ∧
      KeepsRegs [0,1,12] x.regs z.regs ∧ z.ram = x.ram) := by
  apply GuardCert.atPc h.pc
  guard_step ip209d52 with []
  guard_step ip209d54 with [h.cx]
  guard_step ip209d57 with [PrepMap.cmov32X,h.code]
  guard_step ip209d5b with [PrepCert.Form.move32X]
  refine .done ⟨rfl,?_,?_,h.ram⟩
  · simp [equal32]
  · apply h.keep.trans
    intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.2]

end Kernel.Proofs.Direct.EntryRestore.Nic.Wait
