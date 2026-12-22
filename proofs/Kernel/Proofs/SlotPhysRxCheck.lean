import Lean
import Kernel.Proofs.NicAdminMacBaseRxCheck
import Kernel.Proofs.SlotPhysRandomEntry

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open Lean Meta Elab Command
set_option autoImplicit false

def PhysX.Segment (p q : Addr) (cost : Nat) : Prop :=
  ∀ {x y c}, Kernel.Proofs.Direct.RandomRun.Mixing x c p y →
    SCertX cost y (Kernel.Proofs.Direct.RandomRun.Mixing x c q)

private def xRoot : Name := `Kernel.Proofs.Direct.SlotModel.StackCopy.PhysX
private def xsRoot : Name := `Kernel.Proofs.Direct.SlotModel.StackCopy.PhysXS
private def sxRoot : Name := `Kernel.Proofs.Direct.SlotModel.StackCopyX.Local

private def trackMap : List (Name × Name) :=
  [(``HighCert.ATrackT,``HighCert.ATrackX),(``HighCert.ATrackT.done,``HighCert.ATrackX.done),
   (``HighCert.ATrackT.issue,``HighCert.ATrackX.issue),
   (``HighCert.ATrackT.bind,``HighCert.ATrackX.bind),
   (``HighCert.ATrackT.weaken,``HighCert.ATrackX.weaken),
   (``HighCert.ATrackT.atPc,``HighCert.ATrackX.atPc),
   (``HighCert.ATrackT.ofStack,``HighCert.ATrackX.ofStack),
   (``HighCert.ATrackT.iterate,``HighCert.ATrackX.iterate),
   (``HighCert.ATrackT.mono,``HighCert.ATrackX.mono)]

private def stackMap : List (Name × Name) :=
  [(``SCert,``SCertX),(``SCert.done,``SCertX.done),(``SCert.issue,``SCertX.issue),
   (``Rules.bind,``RulesX.bind),
   (``Local.Kernel.Proofs.Direct.SlotModel.RandomRun.Segment,``PhysX.Segment)]

private def mapped (n : Name) : Bool :=
  trackMap.any (·.1 == n) || stackMap.any (·.1 == n)

private def tracky (e : Expr) : Bool := e.getUsedConstants.contains ``HighCert.ATrackT

private def stacky (e : Expr) : Bool :=
  let u := e.getUsedConstants
  u.contains ``SCert || u.contains ``SlotModel.Cert ||
    u.contains ``Local.Kernel.Proofs.Direct.SlotModel.RandomRun.Segment

private def issueAt (t : Expr) : Option (Bool × Nat × Nat × Nat) :=
  if t.isAppOfArity ``HighCert.ATrackT.issue 15 then some (true,7,8,13)
  else if t.isAppOfArity ``SCert.issue 11 then some (false,3,4,9)
  else none

private def symbolic (e : Expr) : Bool :=
  (e.find? fun t => match issueAt t with
    | some (_,ip,_,_) => (t.getAppArgs[ip]!).hasLooseBVars || (t.getAppArgs[ip]!).hasFVar
    | none => false).isSome

private partial def unfoldAll (env : Environment) (inl : Name → Bool) (e : Expr) (fuel : Nat) : Expr :=
  match fuel with
  | 0 => e
  | fuel+1 =>
    let e' := e.replace fun t =>
      match t.getAppFn with
      | .const n us =>
        if inl n then
          match env.find? n with
          | some (.thmInfo d) => some ((d.value.instantiateLevelParams d.levelParams us).beta t.getAppArgs)
          | _ => none
        else none
      | _ => none
    if e' == e then e else unfoldAll env inl e' fuel

private partial def convert (env : Environment) (w : Expr) (e : Expr) : Expr :=
  e.replace fun t =>
    match issueAt t with
    | some (track,ip,io,ti) =>
      let args := t.getAppArgs.map (convert env w)
      let tx := mkAppN (mkConst ``tameX_of_tame) #[args[ip]!,args[io]!,args[ti]!,mkConst ``bool_true_rfl]
      let args := args.set! ti tx
      if track then some (mkAppN (mkApp (mkConst ``HighCert.ATrackX.issue) w) args)
      else some (mkAppN (mkConst ``SCertX.issue) args)
    | none =>
      match t with
      | .const n us =>
        match trackMap.find? (·.1 == n) with
        | some (_,m) => some (mkApp (.const m us) w)
        | none =>
          match stackMap.find? (·.1 == n) with
          | some (_,m) => some (.const m us)
          | none =>
            if env.contains (xRoot ++ n) then some (mkApp (.const (xRoot ++ n) us) w)
            else if env.contains (xsRoot ++ n) then some (.const (xsRoot ++ n) us)
            else if env.contains (sxRoot ++ n) then some (.const (sxRoot ++ n) us)
            else none
      | _ => none

abbrev PhysXM := StateRefT NameSet CommandElabM

private def inScope (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private partial def prepare (n : Name) : PhysXM Unit := do
  if mapped n || (← get).contains n then return
  let env ← getEnv
  if env.contains (xRoot ++ n) || env.contains (xsRoot ++ n) || env.contains (sxRoot ++ n) then
    return
  let some (.thmInfo d) := env.find? n | return
  if tracky d.type then
    for dep in d.value.getUsedConstants do
      if inScope dep then prepare dep
    let inl := (← get).contains
    let v := unfoldAll (← getEnv) inl d.value 64
    if symbolic v then
      modify (·.insert n)
      return
    let env ← getEnv
    let decl ← liftTermElabM do
      withLocalDecl `w .implicit (mkConst ``Kernel.Spec.World.InitialWorld) fun w => do
        let ty ← mkForallFVars #[w] (convert env w (unfoldAll env inl d.type 64))
        let val ← mkLambdaFVars #[w] (convert env w v)
        return { name := xRoot ++ n, type := ty, value := val, levelParams := d.levelParams : TheoremVal }
    try
      liftCoreM (addDecl (.thmDecl decl))
    catch ex =>
      throwError "PhysX recheck failed for {n}\n{ex.toMessageData}"
  else if stacky d.type then
    unless (`Kernel.Proofs.Direct).isPrefixOf n do return
    if d.type.getUsedConstants.contains ``Local.Kernel.Proofs.Direct.SlotModel.RandomRun.Segment then
      for dep in d.value.getUsedConstants do
        if inScope dep then prepare dep
      let inl := (← get).contains
      let v := unfoldAll (← getEnv) inl d.value 64
      if symbolic v then
        modify (·.insert n)
        return
      let env ← getEnv
      let decl ← liftTermElabM do
        withLocalDecl `w .implicit (mkConst ``Kernel.Spec.World.InitialWorld) fun w => do
          let ty := convert env w (unfoldAll env inl d.type 64)
          let val := convert env w v
          return { name := xsRoot ++ n, type := ty, value := val, levelParams := d.levelParams : TheoremVal }
      try
        liftCoreM (addDecl (.thmDecl decl))
      catch ex =>
        throwError "PhysX segment recheck failed for {n}\n{ex.toMessageData}"
      return
    let saved := (← getThe Command.State).messages
    let rel := n.replacePrefix `Kernel.Proofs.Direct .anonymous
    elabCommand (← `(tamex_read $(mkIdent rel)))
    if (← getEnv).contains (sxRoot ++ n) then return
    modifyThe Command.State fun s => { s with messages := saved }
    modify (·.insert n)
    for dep in d.value.getUsedConstants do
      if inScope dep then prepare dep

elab "physx_read " id:ident : command => do
  let n := id.getId
  discard <| (prepare n).run {}
  unless (← getEnv).contains (xRoot ++ n) do
    throwError "No public RX-skip track produced for {n}"

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
physx_read Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.writeByte
physx_read Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.toCopy
physx_read Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.zeroToCopy
physx_read Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.fromCopy
physx_read Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.accessGranted
physx_read Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.accessDenied
physx_read Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.rekey
physx_read Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.invokeData
physx_read Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.invokeKey
end Kernel.Proofs.Direct.SlotModel.StackCopy
