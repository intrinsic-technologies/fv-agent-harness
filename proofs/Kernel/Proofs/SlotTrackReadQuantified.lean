import Lean
import Kernel.Proofs.SlotTrackRandomBytes
import Kernel.Proofs.SlotStackCopy
import Kernel.Proofs.SysTransitionAccessStack

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

section Rules
variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Track.Rules.load64Rip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    {rex : UInt8} {r : BitVec 3}
    (site : SlotModel.Site pc (Kernel.Proofs.Direct.Form.load64 rex r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Inputs a 8)
    (cont : HighCert.ATrackT C TimeKeep D J n ⟨next,x.put (Kernel.Proofs.Direct.Form.operandReg rex r)
      (memLoad x.ram a 64),x.flags,x.ram⟩ Q) :
    HighCert.ATrackT C TimeKeep D J (n+1) x Q :=
  Track.load64Rip site a next hd hf ip safe cont

end Rules

open Lean Meta Elab Command

private def slotRoot : Name := `Kernel.Proofs.Direct.SlotModel

private def trackName (n : Name) : Name :=
  if (``SlotModel.Cert).isPrefixOf n then
    n.replacePrefix ``SlotModel.Cert `Kernel.Proofs.Direct.SlotModel.StackCopy.Track.Rules
  else if slotRoot.isPrefixOf n then
    n.replacePrefix slotRoot `Kernel.Proofs.Direct.SlotModel.StackCopy.Track
  else `Kernel.Proofs.Direct.SlotModel.StackCopy.Track.Local ++ n

private def stackName (n : Name) : Name :=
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

private def certified (ty : Expr) : Bool :=
  let used := ty.getUsedConstants
  used.contains ``SlotModel.Cert || used.contains ``SlotModel.RandomRun.Segment

private def tameAt (pc op site : Expr) : Expr :=
  mkAppN (mkConst ``tame_auto) #[pc,op,site,mkConst ``bool_true_rfl,mkConst ``mxField_rfl]

private partial def liftE (cdj : Array Expr) (ty pf : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← whnf ty
  if ty.isAppOfArity ``SCert 3 then
    let args := ty.getAppArgs
    let keep := mkConst ``Kernel.Proofs.Direct.SlotModel.StackCopy.TimeKeep
    let pre := #[cdj[0]!,keep,cdj[1]!,cdj[2]!]
    return some (mkAppN (mkConst ``Kernel.Proofs.Direct.SlotModel.HighCert.ATrackT) (pre ++ args),
      mkAppN (mkConst ``Kernel.Proofs.Direct.SlotModel.HighCert.ATrackT.ofStack) (pre ++ args ++
        #[pf,mkConst ``Kernel.Proofs.Direct.SlotModel.StackCopy.TimeKeep.awayStack]))
  match ty with
  | .forallE nm bt body bi =>
    if bt.getUsedConstants.contains ``SCert then return none
    withLocalDecl nm bi bt fun x => do
      let some (t,p) ← liftE cdj (body.instantiate1 x) (mkApp pf x) | return none
      return some (← mkForallFVars #[x] t, ← mkLambdaFVars #[x] p)
  | _ =>
    if ty.isAppOfArity ``Exists 2 then
      let α := ty.appFn!.appArg!
      let P := ty.appArg!
      let us := ty.getAppFn.constLevels!
      withLocalDecl `n .default α fun n => do
        let Pn ← whnf (mkApp P n)
        withLocalDecl `h .default Pn fun h => do
          let some (t,p) ← liftE cdj Pn h | return none
          let P' ← mkLambdaFVars #[n] t
          let f ← mkLambdaFVars #[n,h] p
          return some (mkApp2 (.const ``Exists us) α P',
            mkAppN (.const ``Exists.imp us) #[α,P,P',f,pf])
    else if ty.getUsedConstants.contains ``SCert then return none
    else return some (ty,pf)

private def liftStack (sn : Name) (cdj : Array Expr) : MetaM (Option (Expr × Expr)) := do
  let some info := (← getEnv).find? sn | return none
  liftE cdj info.type (mkConst sn (info.levelParams.map Level.param))

private def internal (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof" || s.startsWith "_aux" || s.startsWith "match_" ||
      s.startsWith "eq_" || s.startsWith "_eq"
  | _ => false

private def replay (env : Environment) (cdj : Array Expr) (e : Expr) : Expr :=
  let keep := mkConst ``Kernel.Proofs.Direct.SlotModel.StackCopy.TimeKeep
  let pre := #[cdj[0]!,keep,cdj[1]!,cdj[2]!]
  let steps := e.replace fun t =>
    if t.isAppOfArity ``SlotModel.Cert.jump 12 then
      some (mkApp (mkAppN (mkConst ``Kernel.Proofs.Direct.SlotModel.StackCopy.Track.Rules.jump) (#[cdj[0]!,cdj[1]!,cdj[2]!] ++ t.getAppArgs))
        (mkConst ``bool_true_rfl))
    else if t.isAppOfArity ``SlotModel.Cert.issue 8 then
      let args := t.getAppArgs
      let safe := mkApp3 (mkConst ``Kernel.Proofs.Direct.SlotModel.StackCopy.silentKeep) args[4]! args[1]!
        (mkLambda `q .default (mkConst ``Sample) (mkConst ``InStack.nil))
      some (mkApp (mkApp (mkAppN (mkConst ``Kernel.Proofs.Direct.SlotModel.HighCert.ATrackT.issue) (pre ++ args)) safe)
        (tameAt args[3]! args[4]! args[5]!))
    else none
  steps.replace fun t => match t with
    | .const n _ =>
      if n == ``SlotModel.Cert then some (mkAppN (mkConst ``Kernel.Proofs.Direct.SlotModel.HighCert.ATrackT) pre)
      else if n == ``SlotModel.Cert.done then some (mkAppN (mkConst ``Kernel.Proofs.Direct.SlotModel.HighCert.ATrackT.done) pre)
      else if !internal n && env.contains (trackName n) then
        some (mkAppN (mkConst (trackName n)) cdj)
      else none
    | _ => none

private partial def ensure (cdjTypes : Array Expr) (n : Name) : MetaM Unit := do
  let env ← getEnv
  if env.contains (trackName n) then return
  let some (.thmInfo d) := env.find? n | return
  unless certified d.type do return
  let mk (body : Array Expr → MetaM (Expr × Expr)) : MetaM Unit := do
    withLocalDecl `C .implicit cdjTypes[0]! fun c =>
    withLocalDecl `D .implicit cdjTypes[1]! fun dd =>
    withLocalDecl `J .implicit cdjTypes[2]! fun j => do
      let (ty,val) ← body #[c,dd,j]
      let ty ← mkForallFVars #[c,dd,j] ty
      let val ← mkLambdaFVars #[c,dd,j] val
      let decl : TheoremVal := { name := trackName n, type := ty, value := val, levelParams := d.levelParams }
      addDecl (.thmDecl decl)
  if env.contains (stackName n) then
    let lifted ← withLocalDecl `C .implicit cdjTypes[0]! fun c =>
      withLocalDecl `D .implicit cdjTypes[1]! fun dd =>
      withLocalDecl `J .implicit cdjTypes[2]! fun j => do
        return (← liftStack (stackName n) #[c,dd,j]).isSome
    if lifted then
      mk fun cdj => do
        let some r ← liftStack (stackName n) cdj | throwError "lift failed for {n}"
        return r
      return
  for dep in d.value.getUsedConstants do
    if (`Kernel.Proofs.Direct).isPrefixOf dep || (`_private.Kernel.Proofs).isPrefixOf dep then
      ensure cdjTypes dep
  let env ← getEnv
  mk fun cdj => return (replay env cdj d.type, replay env cdj d.value)

elab "track_read_quantified " id:ident : command => liftTermElabM do
  let cTy := mkSort Level.zero
  let dTy ← Term.elabType (← `(Addr → Prop))
  let jTy ← Term.elabType (← `(Addr → UInt8 → Prop))
  let n := slotRoot ++ id.getId
  ensure #[cTy,dTy,jTy] n
  unless (← getEnv).contains (trackName n) do
    throwError "Expected a slot certificate at {n}"

end Kernel.Proofs.Direct.SlotModel.StackCopy
