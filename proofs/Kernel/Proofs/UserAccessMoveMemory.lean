import Kernel.Proofs.UserAccessMoveReg
import X86Proofs.Instructions.Lea.Operation

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {i : Fin 16} {s : BusCpu} {n : Nat} {c : Instruction_Context} {ip : Addr} {w : Int}

theorem StackRun.lea (width : w = 16 ∨ w = 32 ∨ w = 64)
    (addr : Addr) (k : Runtime.Bits w → SM Unit) (tail : ∀ v, StackRun i s (k v)) :
    StackRun i s (liftM (Instructions.Operations.LEA w addr) >>= k) := by
  obtain ⟨b,_,rfl⟩ := MoveWidth.nat (w := w) (.inr width)
  exact step _ _ (leaSpec b addr) (fun z => lea_operation z b (by omega) addr) (tail _)

namespace MoveStep

theorem relative (legacy : UserInstr.Prefix.Legacy s c) (rip : Bool) (off next : Addr)
    (k : Addr → SM Unit) (rest : ∀ addr, MoveStep i s n (k addr)) :
    MoveStep i s n (liftM (Handle_RIP_Relative_Address c.address_size rip off next) >>= k) := by
  rcases legacy.address with h|h <;> rw [h]
  · exact step _ _ _ (liftM_run_of_ok (handleRIPRelativeAddress32_run _ _ _)) (rest _)
  · exact step _ _ _ (liftM_run_of_ok (handleRIPRelativeAddress64_run _ _ _)) (rest _)

variable [inst : Bindings]

theorem lea (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.LEA_GPRv_AGEN ip c mod reg rm) := by
  unfold Instructions.LEA_GPRv_AGEN
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨_,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next p _ (can p adv) ?_
  refine StackRun.lea legacy.operand addr _ ?_
  intro v
  exact GprOnly.stack (((moveAccess d).after j).next p) (.wide _ (.inr legacy.operand) v)

theorem mem88 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOV_MEMb_GPR8_1 ip c mod reg rm) := by
  unfold Instructions.MOV_MEMb_GPR8_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine byte d.mode _ _ _ ?_
  intro src
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next p _ (can p adv) ?_
  refine StackRun.move (w := 8) (.inl rfl) src _ ?_
  exact StackRun.store (h.next p) hs (w := 8) (.inl rfl) src false

theorem mem89 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOV_MEMv_GPRv_1 ip c mod reg rm) := by
  unfold Instructions.MOV_MEMv_GPRv_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine wide d.mode _ (.inr legacy.operand) _ ?_
  intro src
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next p _ (can p adv) ?_
  refine StackRun.move (.inr legacy.operand) src _ ?_
  exact StackRun.store (h.next p) hs (.inr legacy.operand) src false

theorem mem8A (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOV_GPR8_MEMb_1 ip c mod reg rm) := by
  unfold Instructions.MOV_GPR8_MEMb_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine loadWidth h hs (w := 8) (.inl rfl) .Memory_Read (.inl rfl)
    false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.move (w := 8) (.inl rfl) x _ ?_
  exact GprOnly.stack (h.load.next p) (.byte _ _ _)

theorem mem8B (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOV_GPRv_MEMv_1 ip c mod reg rm) := by
  unfold Instructions.MOV_GPRv_MEMv_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine loadWidth h hs (.inr legacy.operand) .Memory_Read (.inl rfl)
    false (by simp) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.move (.inr legacy.operand) x _ ?_
  exact GprOnly.stack (h.load.next p) (.wide _ (.inr legacy.operand) _)

theorem mem86 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.XCHG_MEMb_GPR8_1 ip c mod reg rm) := by
  unfold Instructions.XCHG_MEMb_GPR8_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine byte d.mode _ _ _ ?_
  intro src
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine loadWidth h hs (w := 8) (.inl rfl) .Memory_Read_Modify_Write (.inr rfl)
    true (fun _ => rfl) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.exchange (w := 8) (.inl rfl) x src _ ?_
  exact StackRun.storeThen (h.load.next p) hs (w := 8) (.inl rfl) src true false _ (.byte _ _ _)

theorem mem87 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.Prefix.Advanced ip p → UserInstr.Canonical p)
    (mod : BitVec 2) (reg rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.XCHG_MEMv_GPRv_1 ip c mod reg rm) := by
  unfold Instructions.XCHG_MEMv_GPRv_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n ip mod rm 1 hm) ?_
  rintro ⟨off,seg,p,rip,base⟩ j ⟨which,adv⟩
  refine wide d.mode _ (.inr legacy.operand) _ ?_
  intro src
  refine relative legacy rip off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  have h := (moveAccess d).after j
  refine loadWidth h hs (.inr legacy.operand) .Memory_Read_Modify_Write (.inr rfl)
    true (fun _ => rfl) extra.off p (can p adv) _ ?_
  intro x
  refine StackRun.exchange (.inr legacy.operand) x src _ ?_
  exact StackRun.storeThen (h.load.next p) hs (.inr legacy.operand) src true false _ (.wide _ (.inr legacy.operand) _)

end MoveStep
end Kernel.Proofs.Direct.UserAccess
