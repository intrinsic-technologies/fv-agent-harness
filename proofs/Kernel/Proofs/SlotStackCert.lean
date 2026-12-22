import Lean
import Kernel.Proofs.SlotStackTame
import Kernel.Proofs.SlotAnnotTrack
import Kernel.Proofs.UserCopyRunSlotSuccess

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def KStack (p : Addr) : Prop := 0x1220000 ≤ p.toNat ∧ p.toNat < 0x1240000

def InStack (xs : List (Addr × UInt8)) : Prop := ∀ p v, (p,v) ∈ xs → KStack p

theorem InStack.nil : InStack [] := fun _ _ h => by cases h

inductive SCert : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → SCert 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, InStack (op.eval x sample).write.journal) → Tame pc op →
      (∀ sample, SCert n ((op.eval x sample).apply x) Q) → SCert (n+1) x Q

variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem Rules.bind (h : SCert n x Q) (next : ∀ y, Q y → SCert m y R) : SCert (n+m) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue site hx g safe tame _ ih =>
    rw [Nat.succ_add]
    exact .issue site hx g safe tame fun sample => ih sample next

theorem jcc_first (c : BitVec 4) : (X86Proofs.jccOpcode8 c != 0x55) = true := by
  revert c; decide

theorem Rules.jcc {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4}
    {d : BitVec 8} (site : SlotModel.Site pc (Kernel.Proofs.Direct.Form.jcc c d)) (tgt fall : Addr)
    (hd : pc+2+d.signExtend 64 = tgt) (hf : pc+2 = fall) (low : tgt.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : SCert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then tgt else fall} Q) :
    SCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => InStack.nil) (tame_auto site (jcc_first c) mxField_rfl)
    fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change SCert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]; exact cont

theorem Rules.jump {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : SlotModel.Site pc (Kernel.Proofs.Direct.Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (first : (match bs with | b :: _ => b != 0x55 | [] => false) = true)
    (cont : SCert n {x with pc := dest} Q) : SCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => InStack.nil) (tame_auto site first mxField_rfl) fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]; exact low
  · change SCert n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]; exact cont

theorem InStack.store {a : Addr} {k : Nat} {v : BitVec k} (lo : 0x1220000 ≤ a.toNat)
    (hi : a.toNat + k/8 ≤ 0x1240000) : InStack (Write.store a v).journal := by
  intro p b mem
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  unfold KStack
  rw [addr_sum _ _ (by omega)]
  omega

theorem Rules.callAt {d : BitVec 32} {pc : Addr}
    (site : SlotModel.Site pc (SlotModel.Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside SlotModel.Workspace (x.sp-8) 8)
    (lo : 0x1220000 ≤ (x.sp-8).toNat) (hi : (x.sp-8).toNat + 8 ≤ 0x1240000)
    (cont : SCert n ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    SCert (n+1) x Q := by
  refine .issue site ip ⟨safe,?_⟩ (fun _ => ?_) (tame_auto site rfl mxField_rfl) fun _ => ?_
  · rw [ip,hd]; exact low
  · change InStack (Write.store (x.sp-8) (x.pc+5)).journal
    exact InStack.store lo hi
  · change SCert n ⟨x.pc+5+d.signExtend 64,x.put 4 (x.sp-8),x.flags,
      memStore x.ram (x.sp-8) (x.pc+5)⟩ Q
    rw [ip,hd,hf]; exact cont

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

private def replay (env : Environment) (e : Expr) : Expr :=
  let steps := e.replace fun t =>
    if t.isAppOfArity ``SlotModel.Cert.jump 12 then
      some (mkApp (mkAppN (mkConst ``Rules.jump) t.getAppArgs) (mkConst ``bool_true_rfl))
    else if t.isAppOfArity ``SlotModel.Cert.issue 8 then
      let args := t.getAppArgs
      let safe := mkLambda `sample .default (mkConst ``Sample) (mkConst ``InStack.nil)
      let tame := mkAppN (mkConst ``tame_auto)
        #[args[3]!,args[4]!,args[5]!,mkConst ``bool_true_rfl,mkConst ``mxField_rfl]
      some (mkApp (mkApp (mkAppN (mkConst ``SCert.issue) args) safe) tame)
    else none
  steps.replace fun t => match t with
    | .const n us =>
      if env.contains (targetName n) then some (mkConst (targetName n) us) else none
    | _ => none

private partial def recheck (probe : Bool) (n : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains (targetName n) then return
  let some (.thmInfo d) := env.find? n | return
  unless d.type.getUsedConstants.contains ``SlotModel.Cert do return
  for dep in d.value.getUsedConstants do
    if (`Kernel.Proofs.Direct).isPrefixOf dep || (`_private.Kernel.Proofs).isPrefixOf dep then
      recheck probe dep
  let env ← getEnv
  try
    let type := replay env d.type
    let value := replay env d.value
    addDecl (.thmDecl { name := targetName n, type, value, levelParams := d.levelParams })
  catch ex =>
    if probe then
      logInfo m!"stack probe: {n} fails"
    else
      throwError "Stack journal check failed for {n}\n{ex.toMessageData}"

elab "stack_read " id:ident : command => do
  let n := `Kernel.Proofs.Direct.SlotModel ++ id.getId
  liftCoreM (recheck false n)
  unless (← getEnv).contains (targetName n) do
    throwError "Expected a slot certificate at {n}"

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read UserCopy.Bulk.test
end Kernel.Proofs.Direct.SlotModel.StackCopy
