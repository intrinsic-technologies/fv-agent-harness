import Kernel.Proofs.RoleLoaderCalls
import Kernel.Proofs.RoleLoaderServiceSites
import Kernel.Proofs.NanoTimeSysForms
import Kernel.Proofs.UserMapRunLow

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip208131 : Site 0x208131 (Form.addLoad64 0x48 1 (.rip 0x4ee8)) :=
  ⟨Form.addLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.addLoad64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

structure PrivateCall (x y : View) : Prop where
  pc : y.pc = 0x208158
  sp : y.regs[4] = 0x123ffd0
  bp : y.regs[5] = x.regs[5]
  arg : y.regs[7] = 0xffff800000000000 + privatePage.base
  frame : Frame (fun a => ¬ Window 0x123ffc0 16 a) x.ram y.ram

variable {x y z : View}

theorem ServiceCall.pages (h : ServiceCall x y) :
    Frame (SlotInit.pages 0) x.ram y.ram := by
  apply h.toPushed.frame.mono
  intro a ha
  have := (BootPT.slot_bounds 0).1
  unfold SlotInit.pages Window at ha
  unfold Window
  omega

theorem ServiceCall.lookup (h : ServiceCall x y)
    (layout : UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram 0) :
    UserMap.VaCaller 0 0x103ef0000 0x123ffc8 0x20812c y := by
  refine ⟨⟨h.va,h.sp,by decide,by decide,h.toPushed.word,by decide,?_,tree.frame h.pages⟩,
    h.pc,h.slot⟩
  refine layout.frame (h.toPushed.frame.mono ?_)
  intro a ha
  unfold UserMap.layoutArea Window at ha
  unfold Window
  omega

theorem ServiceCall.returned (h : ServiceCall x y)
    (r : UserMap.Translated 0 0x103ef0000 0x123ffc8 0x20812c y z) :
    Frame (fun a => ¬ Window 0x123ffc0 16 a) x.ram z.ram := by
  refine (h.toPushed.frame.mono ?_).trans (r.frame.mono ?_)
  · intro a ha
    unfold Window at ha ⊢
    omega
  · intro a ha
    change ¬ Window 0x123ffc0 8 a
    unfold Window at ha ⊢
    omega

theorem private_argument (pc : x.pc = 0x20812c)
    (pa : x.regs[0] = privatePage.base) (layout : UserMap.LayoutWords x.ram) :
    Cert 10 x (fun y => y.pc = 0x208158 ∧ y.regs[4] = x.regs[4] ∧ y.regs[5] = x.regs[5] ∧
      y.regs[7] = 0xffff800000000000 + privatePage.base ∧ y.ram = x.ram) := by
  have layout0 : memLoad x.ram 0x20d020#64 64 = 0xbc0000000#64 := (layout.base 0).read
  have addr : x.regs[0] = 0xbc3ef0000#64 := pa
  apply Cert.atPc pc
  loader_offset []
  reg_step ip208131 with [Form.addLoad64,layout0]
  · direct_bounds
  loader_pa_cmp [addr,layout0]
  loader_private_addr [addr]
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,rfl⟩
  simp
  rfl

theorem service_page (pc : x.pc = 0x208118) (sp : x.regs[4] = 0x123ffd0)
    (layout : UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram 0)
    (mapped : UserMap.Mapped x.ram 0 0x103ef0000) :
    Cert 59 x (PrivateCall x) := by
  refine (service_call pc sp).bind (m := 56) fun y h => ?_
  have caller := h.lookup layout tree
  have live := mapped.frame (by decide) h.pages
  refine (UserMap.boot_roles_va caller live).bind (m := 10) fun z r => ?_
  have f := h.returned r.1
  have stable : UserMap.LayoutWords z.ram := by
    refine layout.frame (f.mono ?_)
    intro a ha
    unfold UserMap.layoutArea Window at ha
    unfold Window
    omega
  have bp := (r.1.regs 5 (by decide) (by decide)).trans (h.regs 5 (by decide) (by decide))
  apply (private_argument r.1.pc r.2 stable).weaken
  intro t arg
  refine ⟨arg.1,arg.2.1.trans r.1.sp,arg.2.2.1.trans bp,arg.2.2.2.1,?_⟩
  rw [arg.2.2.2.2]
  exact f

end Kernel.Proofs.Direct.RoleLoader
