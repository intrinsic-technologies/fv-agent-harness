import Kernel.Proofs.UserAccessMoveExt
import Kernel.Proofs.UserAccessMoveMemory

namespace Kernel.Proofs.Direct.UserAccess.MoveStep
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {i : Fin 16} {s : BusCpu} {n : Nat} {c : Instruction_Context} {ip p : Addr}
  {m w : Int}

private theorem endImmediate (low : ip.toNat < 2^46)
    (adv : UserInstr.Prefix.Advanced (BitVec.add ip 2#64) p) (k : Nat) (hk : k ≤ 4) :
    UserInstr.Canonical (BitVec.add p (BitVec.ofNat 64 k)) := by
  obtain ⟨l,le,rfl⟩ := adv
  have h := UserInstr.Canonical.next low (k := 2+l+k) (by omega)
  rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at h
  exact h

private theorem advance (p : Addr) (size : m = 16 ∨ m = 32) (k : Addr → SM Unit)
    (tail : MoveStep i s n (k (BitVec.add p (BitVec.ofNat 64 (m.toNat/8))))) :
    MoveStep i s n (Std.Integer.Positive_Divide m 8 >>= fun q =>
      liftM (Std.Bits.Add_int (n := 64) p q) >>= k) := by
  rcases size with rfl|rfl
  · refine step _ _ (2 : Int) (fun _ => rfl) ?_
    exact step _ _ (BitVec.add p 2#64) (fun _ => rfl) tail
  · refine step _ _ (4 : Int) (fun _ => rfl) ?_
    exact step _ _ (BitVec.add p 4#64) (fun _ => rfl) tail

variable [inst : Bindings]

private theorem immediate (d : UserInstr.DecoderState inst i s) (p : Addr) (sz : m = 8 ∨ m = 16 ∨ m = 32)
    (le : m ≤ w) (k : Runtime.Bits w → SM Unit) (tail : ∀ x j, MoveStep i s j (k x)) :
    MoveStep i s n (Mem_Fetch p m >>= fun x =>
      Std.Bits.Sign_Extend (source_size := m) x w >>= k) := by
  obtain ⟨b,_,rfl⟩ := MoveWidth.nat (w := m) (by unfold MoveWidth; omega)
  refine read _ _ (d.fetch p b (by omega)) ?_
  intro x j
  rw [stdSignExtend_eq_pure (n := b) _ (by omega) (by omega : (↑(b : Int).toNat : Int) ≤ w)]
  exact step _ _ _ (fun _ => rfl) (tail _ j)

theorem regC6 (d : UserInstr.DecoderState inst i s) (low : ip.toNat < 2^46) (rm : BitVec 3) :
    MoveStep i s n (Instructions.MOV_GPR8_IMMb_C6r0 (BitVec.add ip 2#64) c rm) := by
  let a := BitVec.add ip 2#64
  have can := endImmediate low (p := a) ⟨0,by decide,by simp [a]⟩ 1 (by decide)
  unfold Instructions.MOV_GPR8_IMMb_C6r0
  refine immediate d a (m := 8) (w := 8) (.inl rfl) (by decide) _ ?_
  intro x j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine step _ _ (BitVec.add a 1#64) (fun _ => rfl) ?_
  refine next _ _ can ?_
  refine StackRun.move (w := 8) (.inl rfl) x _ ?_
  exact GprOnly.stack (((moveAccess d).after j).next _) (.byte _ _ _)

theorem regC7 (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (low : ip.toNat < 2^46) (rm : BitVec 3) :
    MoveStep i s n (Instructions.MOV_GPRv_IMMz (BitVec.add ip 2#64) c rm) := by
  let a := BitVec.add ip 2#64
  obtain ⟨sz,le⟩ := minOperand legacy.operand
  have can := endImmediate low (p := a) ⟨0,by decide,by simp [a]⟩
    ((Std.Integer.Min c.operand_size 32).toNat/8) (by omega)
  unfold Instructions.MOV_GPRv_IMMz
  refine immediate d a (.inr sz) le _ ?_
  intro x j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine advance a sz _ ?_
  refine next _ _ can ?_
  refine StackRun.move (.inr legacy.operand) x _ ?_
  exact GprOnly.stack (((moveAccess d).after j).next _) (.wide _ (.inr legacy.operand) _)

theorem memC6 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (low : ip.toNat < 2^46)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOV_MEMb_IMMb_1 (BitVec.add ip 2#64) c mod rm) := by
  unfold Instructions.MOV_MEMb_IMMb_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n (BitVec.add ip 2#64) mod rm 1 hm) ?_
  rintro ⟨off,seg,base,rip,rsp⟩ j ⟨which,adv⟩
  have can := endImmediate low (p := base) adv 1 (by decide)
  refine immediate d base (m := 8) (w := 8) (.inl rfl) (by decide) _ ?_
  intro x l
  refine step _ _ (BitVec.add base 1#64) (fun _ => rfl) ?_
  refine relative legacy rip off _ _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  refine guard (c.lock_prefix_present = true) _ ?_
  refine step _ _ (BitVec.add base 1#64) (fun _ => rfl) ?_
  refine next _ _ can ?_
  refine StackRun.move (w := 8) (.inl rfl) x _ ?_
  exact StackRun.store (((moveAccess d).after l).next _) hs (w := 8) (.inl rfl) x false

theorem memC7 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (low : ip.toNat < 2^46)
    (mod : BitVec 2) (rm : BitVec 3) (hm : mod ≠ 3) :
    MoveStep i s n (Instructions.MOV_MEMv_IMMz_1 (BitVec.add ip 2#64) c mod rm) := by
  obtain ⟨sz,le⟩ := minOperand legacy.operand
  unfold Instructions.MOV_MEMv_IMMz_1
  refine bind _ _ (UserInstr.Prefix.effective d legacy n (BitVec.add ip 2#64) mod rm 1 hm) ?_
  rintro ⟨off,seg,base,rip,rsp⟩ j ⟨which,adv⟩
  have can := endImmediate low (p := base) adv ((Std.Integer.Min c.operand_size 32).toNat/8)
    (by omega)
  refine immediate d base (.inr sz) le _ ?_
  intro x l
  refine advance base sz _ ?_
  refine relative legacy rip off _ _ ?_
  intro addr
  obtain ⟨a,hs⟩ := extra.segment d legacy (seg := seg) which addr
  refine guard (c.lock_prefix_present = true) _ ?_
  refine advance base sz _ ?_
  refine next _ _ can ?_
  refine StackRun.move (.inr legacy.operand) x _ ?_
  exact StackRun.store (((moveAccess d).after l).next _) hs (.inr legacy.operand) x false

end Kernel.Proofs.Direct.UserAccess.MoveStep
