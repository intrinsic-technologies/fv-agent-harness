import Lean
import Kernel.Proofs.SlotStackCert
import Kernel.Proofs.DwordCompareWriteReturn

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def TameX (pc : Addr) (op : Form) : Prop :=
  Tame pc op ∧ pc ≠ FsRun.lm.rxCopyEntryPc

theorem TameX.tame {pc : Addr} {op : Form} (h : TameX pc op) : Tame pc op := h.1

theorem tameX_auto {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (first : (match op.bytes with | b :: _ => b != 0x55 | [] => false) = true)
    (book : (fun s => mxField (op.book s)) = mxField)
    (rx : (pc != FsRun.lm.rxCopyEntryPc) = true) : TameX pc op := by
  refine ⟨tame_auto site first book,fun h => ?_⟩
  rw [h] at rx
  simp at rx

inductive SCertX : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → SCertX 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, InStack (op.eval x sample).write.journal) → TameX pc op →
      (∀ sample, SCertX n ((op.eval x sample).apply x) Q) → SCertX (n+1) x Q

variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem RulesX.bind (h : SCertX n x Q) (next : ∀ y, Q y → SCertX m y R) : SCertX (n+m) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue site hx g safe tame _ ih =>
    rw [Nat.succ_add]
    exact .issue site hx g safe tame fun sample => ih sample next

open Lean Elab Command

private def keepRules : List Name :=
  [``SlotModel.Cert.bind,``SlotModel.Cert.weaken,``SlotModel.Cert.atPc,``SlotModel.Cert.iterate]

private partial def unfoldRules (env : Environment) (e : Expr) (fuel : Nat) : Expr :=
  match fuel with
  | 0 => e
  | fuel+1 =>
    let e' := e.replace fun t =>
      match t.getAppFn with
      | .const n us =>
        if (``SlotModel.Cert).isPrefixOf n && n != ``SlotModel.Cert && !keepRules.contains n then
          match env.find? n with
          | some (.thmInfo d) =>
            some ((d.value.instantiateLevelParams d.levelParams us).beta t.getAppArgs)
          | _ => none
        else none
      | _ => none
    if e' == e then e else unfoldRules env e' fuel

private def targetNameX (n : Name) : Name :=
  if n == ``SlotModel.Cert then ``SCertX
  else if n == ``SlotModel.Cert.done then ``SCertX.done
  else if (``SlotModel.Cert).isPrefixOf n then
    n.replacePrefix ``SlotModel.Cert `Kernel.Proofs.Direct.SlotModel.StackCopy.RulesX
  else `Kernel.Proofs.Direct.SlotModel.StackCopyX.Local ++ n

private partial def convertX (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``SlotModel.Cert.issue 8 then
      let args := t.getAppArgs.map convertX
      let safe := mkLambda `sample .default (mkConst ``Sample) (mkConst ``InStack.nil)
      let tm := mkAppN (mkConst ``tameX_auto)
        #[args[3]!,args[4]!,args[5]!,mkConst ``bool_true_rfl,mkConst ``mxField_rfl,
          mkConst ``bool_true_rfl]
      some (mkApp (mkApp (mkAppN (mkConst ``SCertX.issue) args) safe) tm)
    else none

private def replayX (env : Environment) (e : Expr) : Expr :=
  (convertX (unfoldRules env e 64)).replace fun t => match t with
    | .const n us =>
      if env.contains (targetNameX n) then some (mkConst (targetNameX n) us) else none
    | _ => none

private partial def recheckX (n : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains (targetNameX n) then return
  let some (.thmInfo d) := env.find? n | return
  unless d.type.getUsedConstants.contains ``SlotModel.Cert do return
  for dep in (unfoldRules env d.value 64).getUsedConstants do
    if (`Kernel.Proofs.Direct).isPrefixOf dep || (`_private.Kernel.Proofs).isPrefixOf dep then
      unless (``SlotModel.Cert).isPrefixOf dep && !keepRules.contains dep do
        recheckX dep
  let env ← getEnv
  try
    let type := replayX env d.type
    let value := replayX env d.value
    addDecl (.thmDecl { name := targetNameX n, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "RX-skip stack recheck failed for {n}\n{ex.toMessageData}"

elab "stackx_read " id:ident : command => do
  let n := `Kernel.Proofs.Direct.SlotModel ++ id.getId
  liftCoreM (recheckX n)
  unless (← getEnv).contains (targetNameX n) do
    throwError "Expected a slot certificate at {n}"

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stackx_read DwordCompare.Write.highFd
stackx_read DwordCompare.Write.Pushed.reject
end Kernel.Proofs.Direct.SlotModel.StackCopy
