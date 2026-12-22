import Kernel.Proofs.PrepMsrUserInstrFault

namespace Kernel.Proofs.Direct.UserInstr.SystemOp
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {s : BusCpu}

theorem returnGP (mode : In64BitMode s) (sce : s.IA32_EFER.SCE = 1)
    (user : s.CPL = 3) {w : Int} (width : w = 32 ∨ w = 64) :
    (Instructions.Operations.SYSRET w).run s = (.error (denial false),s) := by
  unfold Instructions.Operations.SYSRET
  rcases width with rfl|rfl
  all_goals
    spec_bind_with rfl
    spec_bind_with mode
    spec_bind_with (get_run s)
    rw [sce]
    spec_bind_with (get_run s)
    rw [user]
    rfl

set_option hygiene false in
local macro "return_width" index:num act:ident : tactic => `(tactic| (
  have sel : Select_Legacy_1_Opcode_07 c true 0 = .ok $index := by
    unfold Select_Legacy_1_Opcode_07
    rw [w]
    rfl
  spec_bind_with (liftM_run_of_ok sel s)
  spec_bind_rfl
  refine (specM_bind_pure_unit_run _ s).trans ?_
  unfold $act
  cases lock : c.lock_prefix_present
  · spec_bind_rfl
    exact returnGP (s := {s with Next_IP := BitVec.add ip 1#64})
      (mode.of_cs_lma_eq rfl rfl) sce user (by decide)
  · rfl))

theorem sysret (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (sce : s.IA32_EFER.SCE = 1) (user : s.CPL = 3) :
    (Decode_Legacy_1_Opcode_07 ip c).run s =
      if c.lock_prefix_present then (.error Prefix.ud,s)
      else (.error (denial false),{s with Next_IP := BitVec.add ip 1#64}) := by
  have bit : ∀ b : BitVec 1, b = 0 ∨ b = 1 := by decide +kernel
  unfold Decode_Legacy_1_Opcode_07
  spec_bind_with mode
  spec_bind_rfl
  rcases bit c.rex_w with w|w
  · return_width 1 Instructions.SYSRET
  · return_width 2 Instructions.SYSRET64

end Kernel.Proofs.Direct.UserInstr.SystemOp
