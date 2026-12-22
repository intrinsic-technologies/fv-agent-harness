import Kernel.Proofs.UserAccessMoveExt
import Kernel.Proofs.UserAccessMoveMemory

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

namespace MoveStep
variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n : Nat} {c : Instruction_Context} {ip : Addr}

theorem memB6 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVZX_GPRv_MEMb_1 ip c mod reg rm) := by
  unfold Instructions.MOVZX_GPRv_MEMb_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine loadWidth h hs (w := 8) (by unfold MoveWidth; decide) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.zero legacy.operand (m := 8) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (.inr legacy.operand) v)

theorem memBE (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVSX_GPRv_MEMb_1 ip c mod reg rm) := by
  unfold Instructions.MOVSX_GPRv_MEMb_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine loadWidth h hs (w := 8) (by unfold MoveWidth; decide) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.sign legacy.operand (m := 8) (by decide) (by have := legacy.operand; omega) x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (.inr legacy.operand) v)

theorem memB7_16 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVZX_GPR16_MEMw ip c mod reg rm) := by
  unfold Instructions.MOVZX_GPR16_MEMw
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 1#1) = true) _ ?_
  refine loadWidth h hs (w := 16) (by unfold MoveWidth; decide) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.zero (w := 16) (by decide) (m := 16) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (w := 16) (by unfold MoveWidth; decide) v)

theorem memB7_32 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVZX_GPR32_MEMw_0 ip c mod reg rm) := by
  unfold Instructions.MOVZX_GPR32_MEMw_0
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 1#1) = true) _ ?_
  refine guard (c.osz_prefix_present = true) _ ?_
  refine loadWidth h hs (w := 16) (by unfold MoveWidth; decide) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.zero (w := 32) (by decide) (m := 16) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (w := 32) (by unfold MoveWidth; decide) v)

theorem memB7_64 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVZX_GPR64_MEMw_0 ip c mod reg rm) := by
  unfold Instructions.MOVZX_GPR64_MEMw_0
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 0#1) = true) _ ?_
  refine loadWidth h hs (w := 16) (by unfold MoveWidth; decide) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.zero (w := 64) (by decide) (m := 16) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (w := 64) (by unfold MoveWidth; decide) v)

theorem memBF_16 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVSX_GPR16_MEMw ip c mod reg rm) := by
  unfold Instructions.MOVSX_GPR16_MEMw
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 1#1) = true) _ ?_
  refine loadWidth h hs (w := 16) (by unfold MoveWidth; decide) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.sign (w := 16) (by decide) (m := 16) (by decide) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (w := 16) (by unfold MoveWidth; decide) v)

theorem memBF_32 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVSX_GPR32_MEMw_0 ip c mod reg rm) := by
  unfold Instructions.MOVSX_GPR32_MEMw_0
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 1#1) = true) _ ?_
  refine guard (c.osz_prefix_present = true) _ ?_
  refine loadWidth h hs (w := 16) (by unfold MoveWidth; decide) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.sign (w := 32) (by decide) (m := 16) (by decide) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (w := 32) (by unfold MoveWidth; decide) v)

theorem memBF_64 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVSX_GPR64_MEMw_0 ip c mod reg rm) := by
  unfold Instructions.MOVSX_GPR64_MEMw_0
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 0#1) = true) _ ?_
  refine loadWidth h hs (w := 16) (by unfold MoveWidth; decide) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.sign (w := 64) (by decide) (m := 16) (by decide) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (w := 64) (by unfold MoveWidth; decide) v)

theorem mem63_64 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVSXD_GPR64_MEMd_0 ip c mod reg rm) := by
  unfold Instructions.MOVSXD_GPR64_MEMd_0
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 0#1) = true) _ ?_
  refine loadWidth h hs (w := 32) (by unfold MoveWidth; decide) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.sign (w := 64) (by decide) (m := 32) (by decide) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (w := 64) (by unfold MoveWidth; decide) v)

theorem mem63_z (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVSXD_GPRz_MEMz ip c mod reg rm) := by
  unfold Instructions.MOVSXD_GPRz_MEMz
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 1#1) = true) _ ?_
  obtain ⟨sz,le⟩ := minOperand legacy.operand
  refine loadWidth h hs (w := Std.Integer.Min c.operand_size 32)
    (by unfold MoveWidth; omega) .Memory_Read
    (.inl rfl) false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.sign legacy.operand (.inr sz) le x _ ?_
  intro v
  exact GprOnly.stack (h.load.next p) (.wide _ (.inr legacy.operand) v)

theorem memC3_32 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVNTI_MEMd_GPR32_1 ip c mod reg rm) := by
  unfold Instructions.MOVNTI_MEMd_GPR32_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine wide d.mode _ (w := 32) (by unfold MoveWidth; decide) _ ?_
  intro x
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard ((not (c.rep_prefix == 0 and not c.osz_prefix_present)) = true) _ ?_
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 1#1) = true) _ ?_
  refine guard (c.osz_prefix_present = true) _ ?_
  refine guard ((c.rep_prefix != 0) = true) _ ?_
  refine next p _ (can p adv) ?_
  refine StackRun.move (w := 32) (by unfold MoveWidth; decide) x _ ?_
  exact StackRun.store (h.next p) hs (w := 32) (by unfold MoveWidth; decide) x true

theorem memC3_64 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOVNTI_MEMq_GPR64 ip c mod reg rm) := by
  unfold Instructions.MOVNTI_MEMq_GPR64
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine wide d.mode _ (w := 64) (by unfold MoveWidth; decide) _ ?_
  intro x
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard ((not (c.rep_prefix == 0 and not c.osz_prefix_present)) = true) _ ?_
  refine guard (c.lock_prefix_present = true) _ ?_
  refine guard ((c.rex_w == 0#1) = true) _ ?_
  refine guard (c.osz_prefix_present = true) _ ?_
  refine guard ((c.rep_prefix != 0) = true) _ ?_
  refine next p _ (can p adv) ?_
  refine StackRun.move (w := 64) (by unfold MoveWidth; decide) x _ ?_
  exact StackRun.store (h.next p) hs (w := 64) (by unfold MoveWidth; decide) x true

end MoveStep
end Kernel.Proofs.Direct.UserAccess
