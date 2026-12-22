import Lean
import Kernel.Proofs.HighCopyStackRxPlan

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.Route
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Away (pc : Addr) (op : Form) : Prop where
  site : SlotModel.Site pc op
  other : pc ≠ 0x205b90

theorem Away.fixed {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (check : (pc == (0x205b90 : Addr)) = false) : Away pc op :=
  ⟨site,beq_eq_false_iff_ne.mp check⟩

theorem Away.opcode {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (check : (op.bytes[0]?.getD 0x55 == 0x55) = false) : Away pc op := by
  refine ⟨site,?_⟩
  intro eq
  subst pc
  have ne : 0 < op.bytes.length := by
    cases h : op.bytes with
    | nil => simp [h] at check
    | cons => exact Nat.succ_pos _
  have pin : pinnedByte ((0x205b90 : Addr).toNat - 0x1ff000 + 0) = 0x55 := by decide +kernel
  have k := congrArg (fun bs : List UInt8 => bs[0]?) site.bytes.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using ne :
    0 < (List.range op.bytes.length).length),List.getElem_range,Option.map_some] at k
  have first : op.bytes[0]? = some 0x55 := k.symm.trans (congrArg some pin)
  simp [first] at check

inductive Cert : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Cert 0 x Q
  | step {n x Q pc op} : Away pc op → x.pc = pc → op.guard x →
      (∀ sample, Allowed (op.eval x sample).write) →
      (∀ sample, Cert n ((op.eval x sample).apply x) Q) → Cert (n+1) x Q

section
variable {x : View} {Q R : View → Prop} {n k : Nat}

theorem Cert.bind (h : Cert n x Q)
    (next : ∀ y, Q y → Cert k y R) : Cert (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step site ip g allowed _ ih =>
    rw [Nat.succ_add]
    exact .step site ip g allowed fun sample => ih sample next

theorem Cert.weaken (h : Cert n x Q) (f : ∀ y, Q y → R y) :
    Cert n x R := h.bind (k := 0) fun y hy => .done (f y hy)

end

inductive Start : Nat → View → (View → Prop) → Prop
  | step {n x Q pc op} : SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, Allowed (op.eval x sample).write) →
      (∀ sample, Cert n ((op.eval x sample).apply x) Q) → Start (n+1) x Q

section
variable {x : View} {Q R : View → Prop} {n k : Nat}

theorem Start.bind (h : Start n x Q) (next : ∀ y, Q y → Cert k y R) : Start (n+k) x R := by
  cases h with
  | step site ip g allowed tail =>
    rw [Nat.succ_add]
    exact .step site ip g allowed fun sample => (tail sample).bind next

theorem Start.weaken (h : Start n x Q) (f : ∀ y, Q y → R y) :
    Start n x R := h.bind (k := 0) fun y hy => .done (f y hy)
end

theorem Start.atPc {n} {x : View} {pc : Addr} {Q : View → Prop} (eq : x.pc = pc)
    (p : Start n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : Start n x Q := by
  rw [← eq] at p
  exact p

theorem Start.push {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {r : UInt8}
    (site : SlotModel.Site pc (SlotModel.Form.push r)) (ip : x.pc = pc)
    (g : Inside Workspace (x.sp-8) 8)
    (tail : ∀ sample, Cert n (((SlotModel.Form.push r).eval x sample).apply x) Q) : Start (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

namespace HighCert
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert (Recorded)
inductive Track (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Track D J 0 x Q
  | step {n x Q} {pc : Addr} {op : Form} : pc ≠ 0x205b90 → SlotModel.HighCert.Origin D J x pc op → x.pc = pc → op.guard x →
      Recorded J x op → (∀ sample, Track D J n ((op.eval x sample).apply x) Q) →
      Track D J (n+1) x Q

theorem Track.memory {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (check : (pc == (0x205b90 : Addr)) = false)
    (site : SlotModel.HighCert.Site D pc op) (ip : x.pc = pc) (g : op.guard x)
    (log : Recorded J x op) (cont : ∀ sample, Track D J n ((op.eval x sample).apply x) Q) :
    Track D J (n+1) x Q :=
  .step (beq_eq_false_iff_ne.mp check) (.memory site (fun sample p v hit low =>
    log sample p v hit fun stk => low stk.slot)) ip g log cont

variable {D : Addr → Prop} {n k : Nat} {x : View} {J : Addr → UInt8 → Prop} {Q R : View → Prop}

theorem Track.ofDirect (h : Cert n x Q) : Track D J n x Q := by
  induction h with
  | done p => exact .done p
  | step site ip g ok _ ih =>
    exact .step site.other (.direct site.site) ip g (fun sample _ _ hit low => (low ((ok sample).dest hit)).elim) ih

theorem Track.bind (h : Track D J n x Q) (next : ∀ y, Q y → Track D J k y R) :
    Track D J (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | step other site ip g log _ ih =>
    rw [Nat.succ_add]
    exact .step other site ip g log fun sample => ih sample next

end HighCert

open Lean Elab Command
private def slotName := `Kernel.Proofs.Direct.SlotModel
private def stackName := `Kernel.Proofs.Direct.SlotModel.StackOnly
private def routeName := `Kernel.Proofs.Direct.SlotModel.StackOnly.Route
private def stackCert := `Kernel.Proofs.Direct.SlotModel.StackOnly.Cert

private def falseRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)

private def markSite (env : Environment) (x : Expr) : Option Expr := do
  let .const name _ := x.getAppFn | none
  guard (slotName.isPrefixOf name && !stackName.isPrefixOf name)
  let some (.thmInfo th) := env.find? name | none
  let mut ty := th.type
  for arg in x.getAppArgs do
    let .forallE _ _ body _ := ty | return ← none
    ty := body.instantiate1 arg
  guard (ty.isAppOfArity `Kernel.Proofs.Direct.SlotModel.Site 2)
  let args := ty.getAppArgs
  let pc := args[0]!
  let op := args[1]!
  let rule := if pc.hasLooseBVars then ``Away.opcode else ``Away.fixed
  return mkApp4 (mkConst rule) pc op x falseRefl

private def ordinary (env : Environment) (x : Expr) : Option Expr := do
  if x.isAppOfArity `Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert.Track.memory 7 then
    return mkApp (mkAppN (mkConst ``HighCert.Track.memory) x.getAppArgs) falseRefl
  if let some site := markSite env x then return site
  let .const n us := x | none
  if n == `Kernel.Proofs.Direct.SlotModel.Site then return mkConst ``Away
  guard (stackName.isPrefixOf n)
  let dst := n.replacePrefix stackName routeName
  guard (env.contains dst)
  return mkConst dst us

private def initial (id : Name) (x : Expr) : Option Expr := do
  if id == `UserCopy.saveAt then
    if x.isConstOf (stackCert ++ `atPc) then return mkConst ``Start.atPc
    if x.isAppOfArity (stackCert ++ `push) 6 then
      let args := x.getAppArgs
      if args[5]!.getAppFn.isConstOf (slotName ++ `UserCopy.pushBP) then
        return mkAppN (mkConst ``Start.push) args
  if [`UserCopy.Bulk.rejected, `UserCopy.Bulk.empty].contains id &&
      x.isConstOf (stackCert ++ `weaken) then return mkConst ``Start.weaken
  if x.isAppOfArity (stackCert ++ `bind) 6 then
    let major := x.getAppArgs[5]!.getAppFn
    if major.isConstOf (stackName ++ `UserCopy.save) ||
        major.isConstOf (stackName ++ `UserCopy.Bulk.enter) ||
        [`UserCopy.Bulk.rejected, `UserCopy.Bulk.accepted].contains id then
      return mkAppN (mkConst ``Start.bind) x.getAppArgs
  none

private def checkRoute (id : Name) (first : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let src := stackName ++ id
  let dst := routeName ++ id
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := d.type.replace fun x =>
    if first && x.isConstOf stackCert then some (mkConst ``Start) else ordinary env x
  let prepared := if first then d.value.replace (initial id) else d.value
  let value := prepared.replace fun x =>
    if first && id == `UserCopy.Bulk.preflight && x.isAppOfArity stackCert 3 &&
        x.getAppArgs[2]!.getAppFn.isConstOf `Kernel.Proofs.Direct.UserCopy.Bulk.Preflight then
      some (mkAppN (mkConst ``Start) x.getAppArgs)

    else if first && x.isConstOf stackCert &&
        [`UserCopy.Bulk.rejected, `UserCopy.Bulk.accepted].contains id then
      some (mkConst ``Start)
    else if first && x.isAppOfArity (slotName ++ `UserCopy.pushBP) 2 then some x
    else ordinary env x
  liftCoreM (addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams }))

elab "highcopy_route_rule " id:ident : command => checkRoute id.getId false
elab "highcopy_start_rule " id:ident : command => checkRoute id.getId true

end Kernel.Proofs.Direct.SlotModel.StackOnly.Route
