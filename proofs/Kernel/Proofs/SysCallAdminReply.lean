import Kernel.Proofs.SysCallAdminReplySites
import Kernel.Proofs.SysCallAdminExit

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {K : Addr → Prop} {x : View} {h : Nat}

theorem replySetupA (ip : x.pc = 0x209e7d) (hh : h < 13) (bp : x.regs[5] = 0x123fe40)
    (tag : memLoad x.ram 0x123fe10 64 = bump h) :
    OtherCert K 4 x (fun y => y.pc = 0x209e8c ∧ y.regs[0] = bump (h*64) ∧
      y.regs[7] = 0x1601000 ∧ y.regs[8] = bump h ∧ KeepsRegs [0,7,8] x.regs y.regs ∧
      y.ram = x.ram) := by
  have addr : (0x123fe40 : Addr) + (0xd0#8).signExtend 64 = 0x123fe10 := by decide
  refine AvoidCert.issue (markOther _ _ NicAdmin.Submit.Reply.ip209e7d rfl unchanged rfl) ip ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.regs[5]+(0xd0#8).signExtend 64) 8
    rw [bp,addr]
    exact inputArea (by decide) (by decide)
  · change OtherCert K 3 ⟨x.pc+4,x.put 8 (memLoad x.ram
      (x.regs[5]+(0xd0#8).signExtend 64) 64),x.flags,x.ram⟩ _
    rw [ip,bp,addr,tag]
    slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209e81 rfl unchanged rfl) with
      [Form.move32X]
    slot_avoid_step (markOther _ _ ip209e84 rfl unchanged rfl) with [PrepPci.shl32]
    slot_avoid_step (markOther _ _ NicAdmin.Submit.Reply.ip209e87 rfl unchanged rfl) with []
    refine .done ⟨rfl,?_,by simp,by simp,?_,rfl⟩
    · simp only [Vector.getElem_set_self,Vector.getElem_set_ne (by decide : 7 < 32)
        (by decide : 0 < 32) (by decide : 7 ≠ 0)]
      exact Direct.NicAdmin.Submit.shifted hh _ _ _
    · intro j hj keep
      simp at keep
      simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem pointerA (ip : x.pc = 0x209e9c) (bp : x.regs[5] = 0x123fe40)
    (ptr : memLoad x.ram 0x123fe08 64 = 0x123fe50) :
    OtherCert K 1 x (fun y => y.pc = 0x209ea0 ∧ y.regs[6] = 0x123fe50 ∧
      KeepsRegs [6] x.regs y.regs ∧ y.ram = x.ram) := by
  have addr : (0x123fe40 : Addr) + (0xc8#8).signExtend 64 = 0x123fe08 := by decide
  refine AvoidCert.issue (markOther _ _ NicAdmin.Submit.Reply.ip209e9c rfl unchanged rfl) ip ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.regs[5]+(0xc8#8).signExtend 64) 8
    rw [bp,addr]
    exact inputArea (by decide) (by decide)
  · change OtherCert K 0 ⟨x.pc+4,x.put 6 (memLoad x.ram
      (x.regs[5]+(0xc8#8).signExtend 64) 64),x.flags,x.ram⟩ _
    rw [ip,bp,addr,ptr]
    refine .done ⟨rfl,by simp [View.put],?_,rfl⟩
    intro j hj keep
    simp at keep
    simp [View.put,Ne.symm keep]

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
