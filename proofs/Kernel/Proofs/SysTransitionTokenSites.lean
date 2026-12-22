import Kernel.Proofs.SlotModelDispatch
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.FsRunPool

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- No instruction here is a user-copy, descriptor-close, or dispatch entry. -/
structure Mark (pc : Addr) (op : Form) : Prop where
  site : SlotModel.Site pc op
  skip : (pc == 0x202310 || pc == 0x208280 || pc == 0x205b90 ||
    pc == 0x205970 || pc == 0x205db0 || pc == 0x200cae) = false
  mx : ∀ s, (op.book s).MXCSR = s.MXCSR

/-- The only possible writes save RBP and the return PC for copy_to_user. -/
def Outside (p : Addr) : Prop := ¬ Window 0x123ff08 16 p

abbrev Code := AvoidCert Outside Mark

theorem Code.project {n : Nat} {x : View} {Q : View → Prop}
    {P : Addr → Prop} {S : Addr → Form → Prop} (code : Code n x Q)
    (kept : ∀ p, P p → Outside p) (site : ∀ pc op, Mark pc op → S pc op) :
    AvoidCert P S n x Q := by
  induction code with
  | done h => exact .done h
  | issue m pc g log _ ih =>
    exact .issue (site _ _ m) pc g (fun q => (log q).mono kept) ih

theorem ip200a3e : Mark 0x200a3e (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a45 : Mark 0x200a45 (Form.cmpMem8 0x48 (.rip 0x26163) 3) :=
  ⟨⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.cmpMem8_local _ _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a4d : Mark 0x200a4d (Form.jcc 5 0x5d) :=
  ⟨⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a4f : Mark 0x200a4f (Form.load64 0x48 1 (.rip 0x26162)) :=
  ⟨⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a56 : Mark 0x200a56 (Form.test64 0x48 0xc9) :=
  ⟨⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a59 : Mark 0x200a59 (Form.jcc 4 0x51) :=
  ⟨⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a5b : Mark 0x200a5b (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a62 : Mark 0x200a62 (Form.cmpImm32 0x48 0xf9 1024) :=
  ⟨⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a69 : Mark 0x200a69 (Form.jcc 7 0x41) :=
  ⟨⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a6b : Mark 0x200a6b (Direct.ProcessRun.cmpDword (.rip 0x261a6) 1) :=
  ⟨⟨ProcessRun.cmpDword_ok _ _ (by trivial) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a72 : Mark 0x200a72 (Form.jcc 5 0x38) :=
  ⟨⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a74 : Mark 0x200a74 (Form.push 0x55) :=
  ⟨⟨Form.push_ok _ (by decide),
    Form.push_local _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a75 : Mark 0x200a75 (Form.move 0x48 0xe5) :=
  ⟨⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a78 : Mark 0x200a78 (Form.load64 0x48 0 (.rip 0xc581)) :=
  ⟨⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a7f : Mark 0x200a7f (Form.move 0x49 0xc0) :=
  ⟨⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a82 : Mark 0x200a82 (Form.shr64 0x49 0xe8 0x20) :=
  ⟨⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a86 : Mark 0x200a86 (Form.imm64 0x48 0xba 0xffff800000000000) :=
  ⟨⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a90 : Mark 0x200a90 (Form.add64 0x48 0xc2) :=
  ⟨⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a93 : Mark 0x200a93 (Form.test64 0x4d 0xc0) :=
  ⟨⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a96 : Mark 0x200a96 (Form.cmov64 0x48 4 0xd0) :=
  ⟨⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a9a : Mark 0x200a9a (Form.call 0x50f1) :=
  ⟨⟨Form.call_ok _,
    Form.call_local _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200a9f : Mark 0x200a9f (Form.test64 0x48 0xc0) :=
  ⟨⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200aa2 : Mark 0x200aa2 (Form.pop 0x5d) :=
  ⟨⟨Form.pop_ok _ (by decide),
    Form.pop_local _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200aa3 : Mark 0x200aa3 (Form.jcc 5 7) :=
  ⟨⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200aa5 : Mark 0x200aa5 (Form.load64 0x48 0 (.rip 0x2610c)) :=
  ⟨⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

theorem ip200aac : Mark 0x200aac (Form.ret) :=
  ⟨⟨Form.ret_ok,
    Form.ret_local,by decide +kernel,by intro s t; rfl⟩,rfl,by intro s; rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
