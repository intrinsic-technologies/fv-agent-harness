import Lean
import Kernel.Proofs.SlotTrackRandom
import Kernel.Proofs.SlotStackReadExt

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem silentKeep (op : Form) (x : View) (h : ∀ q, InStack (op.eval x q).write.journal) :
    ∀ q p b, (p,b) ∈ (op.eval x q).write.journal → ¬ TimeKeep p :=
  fun q => TimeKeep.ofStack (h q)

theorem TimeKeep.awayStack : ∀ p, TimeKeep p → ¬ KStack p :=
  fun _ hk hs => TimeKeep.stack_off hs hk

section Rules
variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem Track.Rules.bind (h : HighCert.ATrackT C TimeKeep D J n x Q)
    (next : ∀ y, Q y → HighCert.ATrackT C TimeKeep D J m y R) :
    HighCert.ATrackT C TimeKeep D J (n+m) x R :=
  h.bind next

theorem Track.Rules.jcc {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4}
    {d : BitVec 8} (site : SlotModel.Site pc (Kernel.Proofs.Direct.Form.jcc c d)) (tgt fall : Addr)
    (hd : pc+2+d.signExtend 64 = tgt) (hf : pc+2 = fall) (low : tgt.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : HighCert.ATrackT C TimeKeep D J n
      {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then tgt else fall} Q) :
    HighCert.ATrackT C TimeKeep D J (n+1) x Q := by
  refine .issue site ip ?_ (silentKeep _ _ fun _ => InStack.nil) (tame_auto site (jcc_first c) mxField_rfl)
    fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change HighCert.ATrackT C TimeKeep D J n
      {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]; exact cont

theorem Track.Rules.jump {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : SlotModel.Site pc (Kernel.Proofs.Direct.Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (first : (match bs with | b :: _ => b != 0x55 | [] => false) = true)
    (cont : HighCert.ATrackT C TimeKeep D J n {x with pc := dest} Q) :
    HighCert.ATrackT C TimeKeep D J (n+1) x Q := by
  refine .issue site ip ?_ (silentKeep _ _ fun _ => InStack.nil) (tame_auto site first mxField_rfl)
    fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]; exact low
  · change HighCert.ATrackT C TimeKeep D J n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]; exact cont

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

private def liftStack (sn : Name) (cdj : Array Expr) : MetaM (Option (Expr × Expr)) := do
  let some info := (← getEnv).find? sn | return none
  forallTelescopeReducing info.type fun xs body => do
    let body ← whnf body
    unless body.isAppOfArity ``SCert 3 do return none
    for x in xs do
      let t ← inferType x
      if t.getUsedConstants.contains ``SCert then return none
    let args := body.getAppArgs
    let keep := mkConst ``Kernel.Proofs.Direct.SlotModel.StackCopy.TimeKeep
    let ty := mkAppN (mkConst ``Kernel.Proofs.Direct.SlotModel.HighCert.ATrackT) (#[cdj[0]!,keep,cdj[1]!,cdj[2]!] ++ args)
    let pf := mkAppN (mkConst ``Kernel.Proofs.Direct.SlotModel.HighCert.ATrackT.ofStack)
      (#[cdj[0]!,keep,cdj[1]!,cdj[2]!] ++ args ++ #[mkAppN (mkConst sn) xs,
        mkConst ``Kernel.Proofs.Direct.SlotModel.StackCopy.TimeKeep.awayStack])
    return some (← mkForallFVars xs ty, ← mkLambdaFVars xs pf)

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
      else if env.contains (trackName n) then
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

elab "track_read " id:ident : command => liftTermElabM do
  let cTy := mkSort Level.zero
  let dTy ← Term.elabType (← `(Addr → Prop))
  let jTy ← Term.elabType (← `(Addr → UInt8 → Prop))
  let n := slotRoot ++ id.getId
  ensure #[cTy,dTy,jTy] n
  unless (← getEnv).contains (trackName n) do
    throwError "Expected a slot certificate at {n}"

track_read RandomRun.blockInit
track_read RandomRun.output
end Kernel.Proofs.Direct.SlotModel.StackCopy
