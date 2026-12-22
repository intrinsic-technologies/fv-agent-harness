import Kernel.Proofs.NicAdminSubmitEntry
import Kernel.Proofs.NicAdminLoadSites
import Kernel.Proofs.MoveWide

namespace Kernel.Proofs.Direct.NicAdmin.Submit.Reply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip209e7d : Site 0x209e7d (Form.load64 0x4c 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209e81 : Site 0x209e81 (Form.move32X 0x44 0xc0) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,Form.move32X_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209e84 : Site 0x209e84 (PrepPci.shl32 0xe0 6) :=
  ⟨ip209db6.checked,ip209db6.stable,by decide +kernel,ip209db6.trace⟩

theorem ip209e87 : Site 0x209e87 (Form.imm32 0xbf 0x1601000) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209e9c : Site 0x209e9c (Form.load64 0x48 6 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209ea0 : Site 0x209ea0 (Form.store64 0x48 1 (.base 6 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209eab : Site 0x209eab (Form.store64 0x48 1 (.base 6 (.d8 56))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209eb7 : Site 0x209eb7 (Form.store64 0x48 1 (.base 6 (.d8 48))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209ec3 : Site 0x209ec3 (Form.store64 0x48 1 (.base 6 (.d8 40))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209ecf : Site 0x209ecf (Form.store64 0x48 1 (.base 6 (.d8 32))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209edb : Site 0x209edb (Form.store64 0x48 1 (.base 6 (.d8 24))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209ee7 : Site 0x209ee7 (Form.store64 0x48 0 (.base 6 (.d8 16))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209eeb : Site 0x209eeb (Form.store64 0x48 2 (.base 6 (.d8 8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

open NicExec (GuardCert)

variable {s dst : Addr} {h : Nat} {x : View}

theorem stack (hs : Slot s) :
    Inside Inputs (s-56) 8 ∧ Inside Inputs (s-64) 8 := by
  rcases hs with rfl | rfl | rfl <;> constructor <;> direct_guard []

theorem setup (ip : x.pc = 0x209e7d) (hs : Slot s) (hh : h < 13)
    (bp : x.regs[5] = s-8) (tag : memLoad x.ram (s-56) 64 = bump h) :
    GuardCert 4 x (fun y => y.pc = 0x209e8c ∧ y.regs[0] = bump (h*64) ∧
      y.regs[7] = 0x1601000 ∧ y.regs[8] = bump h ∧ KeepsRegs [0,7,8] x.regs y.regs ∧
      y.ram = x.ram) := by
  have addr : s-8+(0xd0#8).signExtend 64 = s-56 := by
    rcases hs with rfl | rfl | rfl <;> decide
  refine GuardCert.issue ip209e7d ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.regs[5]+(0xd0#8).signExtend 64) 8
    rw [bp,addr]
    exact (stack hs).1
  · change GuardCert 3 ⟨x.pc+4,x.put 8 (memLoad x.ram
      (x.regs[5]+(0xd0#8).signExtend 64) 64),x.flags,x.ram⟩ _
    rw [ip,bp,addr,tag]
    guard_step ip209e81 with [Form.move32X]
    guard_step ip209e84 with [PrepPci.shl32]
    guard_step ip209e87 with []
    refine .done ⟨rfl,?_,by simp,by simp,?_,rfl⟩
    · simp only [Vector.getElem_set_self,Vector.getElem_set_ne (by decide : 7 < 32) (by decide : 0 < 32) (by decide : 7 ≠ 0)]
      exact shifted hh _ _ _
    · intro j hj keep
      simp at keep
      simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem pointer (ip : x.pc = 0x209e9c) (hs : Slot s)
    (bp : x.regs[5] = s-8) (ptr : memLoad x.ram (s-64) 64 = dst) :
    GuardCert 1 x (fun y => y.pc = 0x209ea0 ∧ y.regs[6] = dst ∧
      KeepsRegs [6] x.regs y.regs ∧ y.ram = x.ram) := by
  have addr : s-8+(0xc8#8).signExtend 64 = s-64 := by
    rcases hs with rfl | rfl | rfl <;> decide
  refine GuardCert.issue ip209e9c ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.regs[5]+(0xc8#8).signExtend 64) 8
    rw [bp,addr]
    exact (stack hs).2
  · apply GuardCert.done
    change x.pc+4 = 0x209ea0 ∧
      (Vector.set x.regs 6 (memLoad x.ram (x.regs[5]+(0xc8#8).signExtend 64) 64))[6] = dst ∧
      KeepsRegs [6] x.regs (Vector.set x.regs 6
        (memLoad x.ram (x.regs[5]+(0xc8#8).signExtend 64) 64)) ∧ x.ram = x.ram
    rw [ip,bp,addr,ptr]
    refine ⟨rfl,by simp,?_,rfl⟩
    intro j hj keep
    simp at keep
    simp [Ne.symm keep]

end Kernel.Proofs.Direct.NicAdmin.Submit.Reply

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

boundary_direction NicAdmin.Submit.Reply.setup
boundary_direction NicAdmin.Submit.Reply.pointer

end Kernel.Proofs.Direct.LoaderBoundary.Direction
