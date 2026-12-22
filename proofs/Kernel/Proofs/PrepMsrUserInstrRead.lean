import Kernel.Proofs.UserInstrOpcode

namespace Kernel.Proofs.Direct.UserInstr.SystemOp
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Ring (s : BusCpu) : Prop where
  long : In64BitMode s
  mode : Current_Mode.run s = (.ok .IA32e_Mode,s)
  user : s.CPL = 3
  vm : s.VMX_Operation_Mode = .Outside_VMX_Operation
  cr : s.CR4 = 0x620

theorem Ring.de {s : BusCpu} (h : Ring s) : X86.CR4.DE.run s = (.ok 0,s) := by
  change (Except.ok (s.CR4.extractLsb' 3 1),s) = _
  rw [h.cr]
  rfl

def Source (a : Prefix.SM Addr) : Prop :=
  (∀ s, Ring s → ∃ x, a.run s = (.ok x,s)) ∨
  (∀ s, Ring s → a.run s = (.error Prefix.ud,s))

theorem gpr (r : BitVec 5) : Source (Read_GPR r 64) :=
  .inl fun s h => ⟨_,readGPR64_run s r h.long⟩

private theorem range5 : ∀ r : BitVec 5,
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
    r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨
    r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 := by
  decide +kernel

local macro "all_indices" idx:ident : tactic => `(tactic| (
  rcases range5 $idx with
    h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst $idx))

theorem crSource (r : BitVec 5) : Source (Read_CR r) := by
  all_indices r
  all_goals first | exact .inr (fun _ _ => rfl) | exact .inl (fun _ _ => ⟨_,rfl⟩)

private def aliasOf (r : BitVec 5) : BitVec 5 :=
  if r == 4 then 6 else if r == 5 then 7 else r

private def drResult (s : BusCpu) (r : BitVec 5) : Result Addr :=
  if r.toNat < 8 then
    .ok (if r == 0 then s.DR0 else if r == 1 then s.DR1 else if r == 2 then s.DR2
      else if r == 3 then s.DR3 else if aliasOf r == 6 then s.DR6 else s.DR7)
  else .error Prefix.ud

private theorem dr_run (r : BitVec 5) {s : BusCpu} (h : Ring s) :
    (Read_DR r).run s = (drResult s r,s) := by
  unfold Read_DR
  spec_bind_with h.de
  all_indices r
  all_goals first | rfl | (spec_bind_with h.de; rfl)

theorem drSource (r : BitVec 5) : Source (Read_DR r) := by
  by_cases valid : r.toNat < 8
  · left
    intro s h
    rw [dr_run r h,drResult,ite_eq_left valid]
    exact ⟨_,rfl⟩
  · right
    intro s h
    rw [dr_run r h,drResult,ite_eq_right valid]

end Kernel.Proofs.Direct.UserInstr.SystemOp
