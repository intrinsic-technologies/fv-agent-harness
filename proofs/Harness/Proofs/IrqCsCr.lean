import Harness.Proofs.IrqCsSilent
import Harness.Proofs.IrqCsMemory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

open X86 X86.Machine X86.Runtime X86.Helpers Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware

open scoped X86.Runtime.Syntax in
private theorem guardedCrIndex : ∀ (r4 r3 : BitVec 1) (reg : BitVec 3),
    let i := Unsigned (concatBits (leftSize := 1) (rightSize := 3) r3 (sliceInclusive reg 2 0))
    let j := Unsigned (concatBits (leftSize := 2) (rightSize := 3)
      (concatBits (leftSize := 1) (rightSize := 1) r4 r3) reg)
    ¬ ((r4 == 1) ||| ((i != 0) &&& (i != 2) &&& (i != 3) &&& (i != 4) &&& (i != 8))) = true →
      j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 8 := by
  decide

private theorem crReadGpr (r : Bits 5) (n : Int) (lo : 0 ≤ n) (hi : n ≤ 64) :
    Stable (Read_GPR r n) := by
  intro s t h
  cases h with
  | same => exact ⟨_, rfl, .same _⟩
  | live ok =>
    obtain ⟨left, right⟩ := ok.long
    rw [X86Proofs.readGPR_run s r n lo hi left, X86Proofs.readGPR_run (gate s) r n lo hi right]
    exact ⟨_, rfl, .live s ok⟩

theorem Checked.X86.Instructions.MOV_CR_CR_GPR32
    (L : LayoutConfig) (sb : StaticPlatformBindings) (tsc : BitVec 64)
    (valid : IrqBindings L sb)
    (ip : Bits 64) (context : Instruction_Context) (reg rm : Bits 3) :
    letI := mkStepBindings sb tsc
    Terminal (_root_.X86.Instructions.MOV_CR_CR_GPR32 ip context reg rm) := by
  letI := mkStepBindings sb tsc
  have _ := valid
  apply Stable.terminal
  unfold _root_.X86.Instructions.MOV_CR_CR_GPR32
  dsimp only
  split
  · exact fun _ t h => ⟨t, rfl, h⟩
  refine Stable.bind (crReadGpr _ 32 (by decide) (by decide)) fun _ => ?_
  split
  · exact fun _ t h => ⟨t, rfl, h⟩
  exact Stable.longBind (fun _ t h => ⟨t, rfl, h⟩)

section
set_option backward.isDefEq.lazyWhnfCore false
set_option maxHeartbeats 1400000
private theorem oneBit (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  rcases (show x.toNat = 0 ∨ x.toNat = 1 by omega) with h|h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

private def crImage (i : Int) (x : Bits 64) (s : ICpu) : Except (Runtime.Error X86.Exception) Unit × ICpu :=
  match i with
  | 0 => (.ok (),{s with CR0 := x})
  | 2 => (.ok (),{s with CR2 := x})
  | 3 =>
    let masked := if s.CR4.extractLsb' 17 1 == 1#1 then x
      else if s.IA32_EFER.LMA == 1#1 || s.CR4.extractLsb' 5 1 == 0#1 then x &&& ~~~0xfe7
      else x &&& ~~~0x1f
    (.ok (),{s with CR3 := masked})
  | 4 => (.ok (),{s with CR4 := x})
  | 8 => (.ok (),{s with APIC_TPR := Runtime.concatBits (leftSize := 4) (rightSize := 4) (Runtime.sliceInclusive x 3 0) 0#4})
  | _ => (.error (.raised (.Exception_Info ⟨UD_Exception,0,0⟩)),s)

private theorem indexValues (idx : Bits 5) :
    idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 ∨ idx.toNat = 3 ∨ idx.toNat = 4 ∨ idx.toNat = 5 ∨ idx.toNat = 6 ∨ idx.toNat = 7 ∨ idx.toNat = 8 ∨ idx.toNat = 9 ∨ idx.toNat = 10 ∨ idx.toNat = 11 ∨ idx.toNat = 12 ∨ idx.toNat = 13 ∨ idx.toNat = 14 ∨ idx.toNat = 15 ∨ idx.toNat = 16 ∨ idx.toNat = 17 ∨ idx.toNat = 18 ∨ idx.toNat = 19 ∨ idx.toNat = 20 ∨ idx.toNat = 21 ∨ idx.toNat = 22 ∨ idx.toNat = 23 ∨ idx.toNat = 24 ∨ idx.toNat = 25 ∨ idx.toNat = 26 ∨ idx.toNat = 27 ∨ idx.toNat = 28 ∨ idx.toNat = 29 ∨ idx.toNat = 30 ∨ idx.toNat = 31 := by
  have h : idx.toNat < 32 := idx.isLt
  omega

local macro "each_register " idx:ident : tactic =>
  `(tactic|
    (rcases indexValues $idx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
     all_goals rw [show $idx = BitVec.ofNat 5 ($idx).toNat from (by simp), h]))

private theorem write_cr_image (s : ICpu) (idx : Bits 5) (v : Bits 64) :
    (Write_CR idx v).run s = crImage (Runtime.Unsigned idx) v s := by
  each_register idx
  all_goals first | rfl | skip
  have pc : (CR4.PCIDE : Runtime.SpecM X86.Exception ICpu _).run s = (.ok (s.CR4.extractLsb' 17 1),s) := rfl
  have pa : (CR4.PAE : Runtime.SpecM X86.Exception ICpu _).run s = (.ok (s.CR4.extractLsb' 5 1),s) := rfl
  have mask : Runtime.Unsigned (BitVec.ofNat 5 3) = 3 := rfl
  unfold crImage Write_CR
  simp only [mask]
  rcases oneBit (s.CR4.extractLsb' 17 1) with h|h <;> rw [h] at pc ⊢
  all_goals spec_run [CR4.PCIDE => pc, CR4.PAE => pa]
  all_goals rcases oneBit (s.CR4.extractLsb' 5 1) with h|h <;> rw [h]
  all_goals rcases oneBit s.IA32_EFER.LMA with h|h <;> rw [h] <;> rfl

end

private theorem crWrite (idx : Bits 5) (v : Bits 64)
    (ok : Unsigned idx = 0 ∨ Unsigned idx = 2 ∨ Unsigned idx = 3 ∨
      Unsigned idx = 4 ∨ Unsigned idx = 8) : Silent (Write_CR idx v) := by
  let f := fun s => (crImage (Unsigned idx) v s).2
  have run : ∀ s, (Write_CR idx v).run s = (.ok (), f s) := by
    intro s
    rw [write_cr_image]
    unfold f
    rcases ok with h|h|h|h|h <;> rw [h] <;> rfl
  have kept : ∀ s c, f {s with CS := c} = {f s with CS := c} := by
    intro s c
    unfold f
    rcases ok with h|h|h|h|h <;> rw [h] <;> rfl
  have cs : ∀ s, (f s).CS = s.CS := by
    intro s
    unfold f
    rcases ok with h|h|h|h|h <;> rw [h] <;> rfl
  exact fun s t h => ⟨(), f s, f t, run s, run t, h.update f kept cs⟩

irq_cs_refresh_actions Is_CR3_Value_Valid, Is_CR4_Value_Valid, VMX.Check_CR0_Fixed_Bits,
  VMX.Check_CR4_Fixed_Bits, VMX.Check_CR3_Target

open Lean Elab Command in
run_cmd do
  for (n, ci) in (← getEnv).constants.map₂.toList do
    if ci.isTheorem && (`JobChannel.HTTPS.Agent.Low.Irq.CsRefresh.Checked.X86).isPrefixOf n &&
        n != ``Checked.X86.Instructions.MOV_CR_CR_GPR32 then
      elabCommand (← `(#print axioms $(mkIdent n)))

open Lean Meta Elab Tactic in
local elab "mov_cr_step " ps:ident+ : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall || t.isLet then return ← replaceMainGoal [(← g.intros).2]
  if t.isAppOf ``SameRead then
    return ← evalTactic (← `(tactic|
      (intro s a lo hi
       first | rfl | simp only [LRead])))
  let p := t.getAppFn.constName?.getD .anonymous
  unless p == ``Stable || p == ``Terminal || p == ``Silent do
    throwError "expected a CS refresh obligation"
  let a := t.appArg!.consumeMData.headBeta.consumeMData
  if let .letE _ _ v body _ := a then
    return ← replaceMainGoal [← g.change (mkApp t.appFn! (body.instantiate1 v))]
  let n := a.getAppFn.constName?.getD .anonymous
  let rule := fun r => do replaceMainGoal (← withReducibleAndInstances (g.applyConst r))
  if n == ``Bind.bind then
    let src := a.appFn!.appArg!.consumeMData
    let head := src.getAppFn.constName?.getD .anonymous
    if head == ``get || head == ``MonadStateOf.get || head == ``getThe then
      return ← rule (p ++ `inspect)
    if p == ``Terminal && (head == ``Std.Bits.Zero || head == ``VM_Exec_Controls1 ||
        head == ``CR0_Guest_Host_Mask || head == ``CR4_Guest_Host_Mask ||
        src.getUsedConstants.contains ``Report_Invalid_Opcode) then
      return ← evalTactic (← `(tactic| exact fun _ t h => ⟨t, rfl, h.outcome _⟩))
    if p == ``Terminal && head == ``IA32_EFER.setLMA then
      return ← rule ``Terminal.tail
    return ← rule (p ++ `bind)
  if n == ``ite || (← isMatcher n) then
    let sub ← g.change (mkApp t.appFn! a)
    let some gs ← splitTarget? sub | throwError "could not split {n}"
    return ← replaceMainGoal gs
  if n == ``IA32_EFER.setLMA then
    return ← evalTactic (← `(tactic|
      (unfold IA32_EFER.setLMA
       exact Terminal.update _ (fun _ _ => rfl) (fun _ => rfl))))
  if p == ``Terminal then return ← rule ``Stable.terminal
  if n == ``Pure.pure then return ← rule (p ++ `ret)
  if p == ``Silent then
    return ← evalTactic (← `(tactic| exact Silent.ret 0#53))
  let checked := `JobChannel.HTTPS.Agent.Low.Irq.CsRefresh.Checked ++ n
  if (← getEnv).contains checked then
    let xs ← ps.mapM fun id => Term.elabTerm id none
    return ← replaceMainGoal (← withReducibleAndInstances (g.apply (mkAppN (mkConst checked) xs)))
  if n == ``Runtime.assert then return ← rule ``Stable.check
  if n == ``MonadLiftT.monadLift || n == ``liftM then
    return ← evalTactic (← `(tactic| first | exact Stable.resultEmpty _ | exact Stable.result _))
  if n == ``Segment_Descriptor.L.partial then
    return ← evalTactic (← `(tactic|
      (unfold Segment_Descriptor.L.partial InitializedBits.readSlice
       split <;> exact fun _ t h => ⟨t, rfl, h⟩)))
  evalTactic (← `(tactic| exact Stable.frame (fun _ _ => rfl) (fun _ => rfl)))

set_option maxHeartbeats 2500000 in
private theorem crMove
    (L : LayoutConfig) (sb : StaticPlatformBindings) (tsc : BitVec 64)
    (valid : IrqBindings L sb) (value : Bits 64) (idx : Int) :
    letI := mkStepBindings sb tsc
    Terminal (_root_.X86.Instructions.Operations.MOV_to_CR 64 value idx) := by
  letI := mkStepBindings sb tsc
  unfold _root_.X86.Instructions.Operations.MOV_to_CR
  repeat' (mov_cr_step L sb tsc valid)

theorem Checked.X86.Instructions.MOV_CR_CR_GPR64
    (L : LayoutConfig) (sb : StaticPlatformBindings) (tsc : BitVec 64)
    (valid : IrqBindings L sb)
    (ip : Bits 64) (context : Instruction_Context) (reg rm : Bits 3) :
    letI := mkStepBindings sb tsc
    Terminal (_root_.X86.Instructions.MOV_CR_CR_GPR64 ip context reg rm) := by
  letI := mkStepBindings sb tsc
  unfold _root_.X86.Instructions.MOV_CR_CR_GPR64
  dsimp only
  split
  · exact fun _ t h => ⟨t, rfl, h.outcome _⟩
  next allowed =>
    have ok := guardedCrIndex context.rex_r4 context.rex_r3 reg allowed
    refine Terminal.bind (crReadGpr _ 64 (by decide) (by decide)) fun _ => ?_
    split
    · exact fun _ t h => ⟨t, rfl, h.outcome _⟩
    refine Terminal.inspect (fun _ _ _ _ => rfl) fun _ => ?_
    split
    · exact fun _ t h => ⟨t, rfl, h.outcome _⟩
    refine Terminal.bind (Stable.update _ (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
    exact Terminal.tail (crMove L sb tsc valid _ _) fun v => crWrite _ v ok

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
