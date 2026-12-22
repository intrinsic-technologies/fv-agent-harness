import Lean
import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.RandomRunSlotMix

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (Mixing localStore)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Local.Kernel.Proofs.Direct.SlotModel.RandomRun.Segment (p q : Addr) (cost : Nat) : Prop :=
  ∀ {x y c}, Mixing x c p y → SCert cost y (Mixing x c q)

section
variable {a b : Addr} {op : Form}

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.Segment.reg (site : SlotModel.Site a op)
    (r : BitVec 5) (sp : r.toNat ≠ 4) (bp : r.toNat ≠ 5)
    (safe : ∀ y : View, y.regs[5] = 0x123fe90 → op.guard y)
    (act : ∀ (y : View) (q : Sample), ∃ v f,
      op.eval {y with pc := a} q = Effect.mk b (y.put r v) f .none) (tm : Tame a op) :
    Local.Kernel.Proofs.Direct.SlotModel.RandomRun.Segment a b 1 := by
  intro x y c h
  apply SCert.atPc h.ip
  refine .issue site rfl (safe _ h.bp) (fun sample => ?_) tm fun sample => ?_
  · obtain ⟨v,f,eq⟩ := act y sample
    rw [eq]
    exact InStack.nil
  obtain ⟨v,f,eq⟩ := act y sample
  rw [eq]
  apply SCert.done
  refine ⟨⟨rfl,?_,?_,h.ptr,h.frame⟩,h.saved⟩
  · simp [Effect.apply,View.put,sp,h.sp]
  · simp [Effect.apply,View.put,bp,h.bp]

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.Segment.spill (site : SlotModel.Site a op)
    (addr : Addr)
    (valid : (addr = 0x123fe08 ∨ 0x123fe10 ≤ addr.toNat) ∧ addr.toNat + 4 ≤ 0x123fe68)
    (safe : ∀ y : View, y.regs[5] = 0x123fe90 → op.guard y)
    (act : ∀ (y : View) (q : Sample), y.regs[5] = 0x123fe90 → ∃ v : BitVec 32,
      op.eval {y with pc := a} q = Effect.mk b y.regs y.flags (.store addr v))
    (tm : Tame a op) :
    Local.Kernel.Proofs.Direct.SlotModel.RandomRun.Segment a b 1 := by
  intro x y c h
  have num : addr.toNat = 0x123fe08 ∨ 0x123fe10 ≤ addr.toNat :=
    valid.1.imp_left fun e => by rw [e]; rfl
  apply SCert.atPc h.ip
  refine .issue site rfl (safe _ h.bp) (fun sample => ?_) tm fun sample => ?_
  · obtain ⟨v,eq⟩ := act y sample h.bp
    rw [eq]
    exact InStack.store (by omega) (by omega)
  obtain ⟨v,eq⟩ := act y sample h.bp
  rw [eq]
  have ptr : Separate addr 4 0x123fe00 8 := by unfold Separate; simp; omega
  have spill : Separate addr 4 0x123fe0c 4 := by unfold Separate; simp; omega
  apply SCert.done
  exact ⟨⟨rfl,h.sp,h.bp,(read_past _ _ v _ _ ptr).trans h.ptr,
    localStore h.frame (by omega) valid.2⟩,(read_past _ _ v _ _ spill).trans h.saved⟩

end

open Lean Elab Command

private def targetName (n : Name) : Name :=
  if n == ``SlotModel.Cert then ``SCert
  else if n == ``SlotModel.Cert.done then ``SCert.done
  else if (``SlotModel.Cert).isPrefixOf n then
    n.replacePrefix ``SlotModel.Cert `Kernel.Proofs.Direct.SlotModel.StackCopy.Rules
  else if (`Kernel.Proofs.Direct.SlotModel.UserCopy).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct.SlotModel.UserCopy
      `Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy
  else if (`Kernel.Proofs.Direct.SlotModel.UserMap).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct.SlotModel.UserMap
      `Kernel.Proofs.Direct.SlotModel.StackCopy.UserMap
  else `Kernel.Proofs.Direct.SlotModel.StackCopy.Local ++ n

private def tameAt (pc op site : Expr) : Expr :=
  mkAppN (mkConst ``tame_auto) #[pc,op,site,mkConst ``bool_true_rfl,mkConst ``mxField_rfl]

private def replay (env : Environment) (e : Expr) : Expr :=
  let steps := e.replace fun t =>
    if t.isAppOfArity ``SlotModel.Cert.jump 12 then
      some (mkApp (mkAppN (mkConst ``Rules.jump) t.getAppArgs) (mkConst ``bool_true_rfl))
    else if t.isAppOfArity ``SlotModel.RandomRun.Segment.reg 9 then
      let args := t.getAppArgs
      some (mkApp (mkAppN (mkConst (targetName ``SlotModel.RandomRun.Segment.reg)) args)
        (tameAt args[0]! args[2]! args[3]!))
    else if t.isAppOfArity ``SlotModel.RandomRun.Segment.spill 8 then
      let args := t.getAppArgs
      some (mkApp (mkAppN (mkConst (targetName ``SlotModel.RandomRun.Segment.spill)) args)
        (tameAt args[0]! args[2]! args[3]!))
    else if t.isAppOfArity ``SlotModel.Cert.issue 8 then
      let args := t.getAppArgs
      let safe := mkLambda `sample .default (mkConst ``Sample) (mkConst ``InStack.nil)
      some (mkApp (mkApp (mkAppN (mkConst ``SCert.issue) args) safe)
        (tameAt args[3]! args[4]! args[5]!))
    else none
  steps.replace fun t => match t with
    | .const n us =>
      if env.contains (targetName n) then some (mkConst (targetName n) us) else none
    | _ => none

private def certified (ty : Expr) : Bool :=
  let used := ty.getUsedConstants
  used.contains ``SlotModel.Cert || used.contains ``SlotModel.RandomRun.Segment

private partial def recheck (n : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains (targetName n) then return
  let some (.thmInfo d) := env.find? n | return
  unless certified d.type do return
  for dep in d.value.getUsedConstants do
    if (`Kernel.Proofs.Direct).isPrefixOf dep || (`_private.Kernel.Proofs).isPrefixOf dep then
      recheck dep
  let env ← getEnv
  let type := replay env d.type
  let value := replay env d.value
  addDecl (.thmDecl { name := targetName n, type, value, levelParams := d.levelParams })

elab "stack_read_mix " id:ident : command => do
  let n := `Kernel.Proofs.Direct.SlotModel ++ id.getId
  liftCoreM (recheck n)
  unless (← getEnv).contains (targetName n) do
    throwError "Expected a slot certificate or segment at {n}"

stack_read_mix RandomRun.mixChain
stack_read_mix RandomRun.scatter
stack_read_mix RandomRun.gather
end Kernel.Proofs.Direct.SlotModel.StackCopy
