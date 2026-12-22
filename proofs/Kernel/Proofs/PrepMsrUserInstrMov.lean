import Kernel.Proofs.PrepMsrUserInstrRead
import Kernel.Proofs.PrepMsrUserInstrFault

namespace Kernel.Proofs.Direct.UserInstr.SystemOp
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def Denied (a : Prefix.SM Unit) : Prop :=
  ∃ invalid, ∀ s, Ring s → a.run s = (.error (denial invalid),s)

theorem Denied.read {a : Prefix.SM Addr} {k : Addr → Prefix.SM Unit}
    (h : Source a) (invalid : Bool)
    (next : ∀ v s, Ring s → (k v).run s = (.error (denial invalid),s)) :
    Denied (a >>= k) := by
  rcases h with ok | bad
  · refine ⟨invalid,fun s r => ?_⟩
    obtain ⟨v,hv⟩ := ok s r
    exact (specM_bind_run _ _ hv).trans (next v s r)
  · exact ⟨true,fun s r => specM_bind_run_error _ _ (bad s r)⟩

private theorem Denied.branch {p : Prop} [Decidable p] {a b : Prefix.SM Unit}
    (yes : Denied a) (no : Denied b) : Denied (if p then a else b) := by
  split
  · exact yes
  · exact no

variable [inst : Bindings]

set_option hygiene false in
local macro "check_cr" op:ident source:ident : tactic => `(tactic| (
  unfold $op
  refine Denied.branch ?_ ?_
  · exact ⟨true,fun _ _ => rfl⟩
  · refine Denied.read ($source _) c.lock_prefix_present ?_
    intro v s h
    cases lock : c.lock_prefix_present
    · spec_bind_with (get_run s)
      rw [h.user]
      rfl
    · rfl))

omit inst in
theorem fromCR (ip : Addr) (c : Instruction_Context) (reg rm : BitVec 3) :
    Denied (Instructions.MOV_CR_GPR64_CR ip c reg rm) := by
  check_cr Instructions.MOV_CR_GPR64_CR crSource

theorem toCR (ip : Addr) (c : Instruction_Context) (reg rm : BitVec 3) :
    Denied (Instructions.MOV_CR_CR_GPR64 ip c reg rm) := by
  check_cr Instructions.MOV_CR_CR_GPR64 gpr

set_option hygiene false in
local macro "check_dr" op:ident source:ident : tactic => `(tactic| (
  unfold $op
  dsimp only
  refine Denied.read ($source _) (c.lock_prefix_present || decide (Runtime.Unsigned
    (Runtime.concatBits (leftSize := 1) (rightSize := 3) c.rex_r3 reg[2:0]) > 7)) ?_
  intro v s h
  cases lock : c.lock_prefix_present
  · spec_bind_with h.mode
    cases high : decide (Runtime.Unsigned
        (Runtime.concatBits (leftSize := 1) (rightSize := 3) c.rex_r3 reg[2:0]) > 7)
    · spec_bind_with h.de
      spec_bind_with (ClockRead.outside h.vm)
      spec_bind_with (get_run s)
      spec_bind_with h.mode
      rw [h.user]
      rfl
    · rfl
  · rfl))

omit inst in
theorem fromDR (ip : Addr) (c : Instruction_Context) (reg rm : BitVec 3) :
    Denied (Instructions.MOV_DR_GPR64_DR ip c reg rm) := by
  check_dr Instructions.MOV_DR_GPR64_DR drSource

theorem toDR (ip : Addr) (c : Instruction_Context) (reg rm : BitVec 3) :
    Denied (Instructions.MOV_DR_DR_GPR64 ip c reg rm) := by
  check_dr Instructions.MOV_DR_DR_GPR64 gpr

end Kernel.Proofs.Direct.UserInstr.SystemOp
