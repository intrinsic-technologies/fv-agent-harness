import Kernel.Proofs.NicAdminSubmitSites
import Kernel.Proofs.LoaderBoundaryDirectionRule

namespace Kernel.Proofs.Direct.NicAdmin.Attr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout NicExec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip2098a0 : Site 0x2098a0 (Form.push 0x55) :=
  ⟨Submit.ip209d70.checked,Submit.ip209d70.stable,by decide +kernel,Submit.ip209d70.trace⟩

theorem ip2098a1 : Site 0x2098a1 (Form.move 0x48 0xe5) :=
  ⟨Submit.ip209d71.checked,Submit.ip209d71.stable,by decide +kernel,Submit.ip209d71.trace⟩

theorem ip2098a4 : Site 0x2098a4 (Form.pushX 0x41 0x57) :=
  ⟨Submit.ip209d74.checked,Submit.ip209d74.stable,by decide +kernel,Submit.ip209d74.trace⟩

theorem ip2098a6 : Site 0x2098a6 (Form.pushX 0x41 0x56) :=
  ⟨Submit.ip209d76.checked,Submit.ip209d76.stable,by decide +kernel,Submit.ip209d76.trace⟩

theorem ip2098a8 : Site 0x2098a8 (Form.pushX 0x41 0x54) :=
  ⟨Submit.ip209d7a.checked,Submit.ip209d7a.stable,by decide +kernel,Submit.ip209d7a.trace⟩

theorem ip2098aa : Site 0x2098aa (Form.push 0x53) :=
  ⟨Submit.ip209d7c.checked,Submit.ip209d7c.stable,by decide +kernel,Submit.ip209d7c.trace⟩

theorem ip2098ab : Site 0x2098ab (Form.subImm32 0x48 0xec 0x100) :=
  ⟨Form.subImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.subImm32_local _ _ _,by decide +kernel,by intro _ _; rfl⟩

theorem ip2098b2 : Site 0x2098b2 (Form.move 0x48 0xf3) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro _ _; rfl⟩

theorem ip2098b5 : Site 0x2098b5 (Form.move 0x49 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro _ _; rfl⟩

theorem ip2098b8 : Site 0x2098b8 (Form.imm32X 0x41 0xbc 0xb2d05e00) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro _ _; rfl⟩

variable {x y : View} {m n : Ram} {r : Regs}

def spill (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore x.ram 0x123fe80 x.regs[5])
    0x123fe78 x.regs[15]) 0x123fe70 x.regs[14]) 0x123fe68 x.regs[12]) 0x123fe60 x.regs[3]

structure Saved (r : Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fe60 64 = r[3]
  r12 : memLoad m 0x123fe68 64 = r[12]
  r14 : memLoad m 0x123fe70 64 = r[14]
  r15 : memLoad m 0x123fe78 64 = r[15]
  bp : memLoad m 0x123fe80 64 = r[5]
  ret : memLoad m 0x123fe88 64 = 0x208e96

theorem Saved.frame (h : Saved r m) (fr : Frame (Window 0x123fe60 48) m n) : Saved r n := by
  have area : Inside (Window 0x123fe60 48) 0x123fe60 48 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(fr.load (a := 0x123fe60) (n := 64) (area.sub 0 8 (by decide))).trans h.bx,
    (fr.load (a := 0x123fe68) (n := 64) (area.sub 8 8 (by decide))).trans h.r12,
    (fr.load (a := 0x123fe70) (n := 64) (area.sub 16 8 (by decide))).trans h.r14,
    (fr.load (a := 0x123fe78) (n := 64) (area.sub 24 8 (by decide))).trans h.r15,
    (fr.load (a := 0x123fe80) (n := 64) (area.sub 32 8 (by decide))).trans h.bp,
    (fr.load (a := 0x123fe88) (n := 64) (area.sub 40 8 (by decide))).trans h.ret⟩

theorem saved (back : memLoad x.ram 0x123fe88 64 = 0x208e96) :
    Saved x.regs (spill x) := by
  constructor <;> direct_readback [spill]
  exact back

theorem frame (x : View) : Frame (fun p => ¬ Window 0x123fe60 40 p) x.ram (spill x) := by
  direct_frame [spill]

structure Start (x y : View) : Prop where
  pc : y.pc = 0x2098be
  sp : y.regs[4] = 0x123fd60
  bp : y.regs[5] = 0x123fe80
  bx : y.regs[3] = 0x123fe98
  cmd : y.regs[15] = 0x123ff18
  base : y.regs[12] = 0xb2d05e00
  keep : KeepsRegs [3,4,5,12,15] x.regs y.regs
  ram : y.ram = spill x

theorem enter (pc : x.pc = 0x2098a0) (sp : x.regs[4] = 0x123fe88)
    (di : x.regs[7] = 0x123ff18) (si : x.regs[6] = 0x123fe98) :
    GuardCert 10 x (Start x) := by
  apply GuardCert.atPc pc
  guard_step ip2098a0 with [sp]
  · direct_guard [sp]
  guard_step ip2098a1 with [sp]
  guard_step ip2098a4 with [sp]
  · direct_guard [sp]
  guard_step ip2098a6 with [sp]
  · direct_guard [sp]
  guard_step ip2098a8 with [sp]
  · direct_guard [sp]
  guard_step ip2098aa with [sp]
  · direct_guard [sp]
  guard_step ip2098ab with [Form.subImm32,Form.sub_value]
  guard_step ip2098b2 with [si]
  guard_step ip2098b5 with [di]
  guard_step ip2098b8 with [Form.imm32X]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_6 =>
    intro j hj ok
    simp at ok
    simp [Ne.symm ok.1,Ne.symm ok.2.1,Ne.symm ok.2.2.1,Ne.symm ok.2.2.2.1,
      Ne.symm ok.2.2.2.2]
  all_goals simp [spill]

end Kernel.Proofs.Direct.NicAdmin.Attr

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
boundary_direction NicAdmin.Attr.enter
end Kernel.Proofs.Direct.LoaderBoundary.Direction
