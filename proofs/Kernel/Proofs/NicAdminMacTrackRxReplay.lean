import Kernel.Proofs.NicAdminMacTrackRxCheck

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Lean Elab Command
set_option autoImplicit false

private def mapped : List (Name × Name) :=
  [(``SlotModel.Cert,``SCertX),(``SlotModel.Cert.done,``SCertX.done),
   (``SlotModel.Cert.bind,``RulesX.bind),
   (``SCert,``SCertX),(``SCert.done,``SCertX.done),(``Rules.bind,``RulesX.bind),
   (``HighCert.ATrackTP,``HighCert.ATrackX),(``HighCert.ATrackTP.done,``HighCert.ATrackX.done),
   (``HighCert.ATrackTP.bind,``HighCert.ATrackX.bind),
   (``HighCert.ATrackTP.weaken,``HighCert.ATrackX.weaken),
   (``HighCert.ATrackTP.mono,``HighCert.ATrackX.mono),
   (``HighCert.ATrackTP.iterate,``HighCert.ATrackX.iterate),
   (``HighCert.ATrackTP.atPc,``HighCert.ATrackX.atPc),
   (``HighCert.ATrackTP.ofStack,``HighCert.ATrackX.ofStack),
   (``HighCert.ATrackTP.keep,``HighCert.ATrackX.keep),
   (``HighCert.ATrackTP.journal_outside,``HighCert.ATrackX.journal_outside)]

private def isMapped (n : Name) : Bool := mapped.any (·.1 == n)

private def subjects : List Name := [``SlotModel.Cert,``SCert,``HighCert.ATrackTP]

private def issueSite (t : Expr) : Option (Name × Nat × Nat × Option Nat) :=
  if t.isAppOfArity ``SlotModel.Cert.issue 8 then some (``SlotModel.Cert.issue,3,4,none)
  else if t.isAppOfArity ``SCert.issue 11 then some (``SCert.issue,3,4,some 9)
  else if t.isAppOfArity ``HighCert.ATrackTP.issue 16 then some (``HighCert.ATrackTP.issue,8,9,some 14)
  else if t.isAppOfArity ``HighCert.ATrackTP.memory 19 then some (``HighCert.ATrackTP.memory,8,9,some 17)
  else none

private def symbolic (e : Expr) : Bool :=
  (e.find? fun t => match issueSite t with
    | some (_,ip,_,_) => (t.getAppArgs[ip]!).hasLooseBVars || (t.getAppArgs[ip]!).hasFVar
    | none => false).isSome

structure TamexDState where
  generic : NameMap Bool := {}
  defs : NameMap Bool := {}

abbrev TamexDM := StateRefT TamexDState CoreM

private def inScope (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private partial def defMentions (n : Name) : TamexDM Bool := do
  if subjects.contains n then return true
  if !inScope n then return false
  if let some b := (← get).defs.find? n then return b
  modify fun s => { s with defs := s.defs.insert n false }
  let env ← getEnv
  let some (.defnInfo d) := env.find? n | return false
  let mut b := false
  for c in d.value.getUsedConstants do
    if ← defMentions c then
      b := true
      break
  modify fun s => { s with defs := s.defs.insert n b }
  return b

private def mentionsM (e : Expr) : TamexDM Bool := do
  for c in e.getUsedConstants do
    if subjects.contains c then return true
    if ← defMentions c then return true
  return false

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

private partial def classify (n : Name) : TamexDM Bool := do
  if let some b := (← get).generic.find? n then return b
  let env ← getEnv
  let some (.thmInfo d) := env.find? n | do
    modify fun s => { s with generic := s.generic.insert n false }
    return false
  if isMapped n || !(← mentionsM d.type) then
    modify fun s => { s with generic := s.generic.insert n false }
    return false
  for dep in d.value.getUsedConstants do
    if (`Kernel.Proofs.Direct).isPrefixOf dep || (`_private.Kernel.Proofs).isPrefixOf dep then
      discard <| classify dep
  let st ← get
  let inl := fun m => (st.generic.find? m).getD false
  let v := unfoldAll env inl d.value 64
  let b := symbolic v
  modify fun s => { s with generic := s.generic.insert n b }
  return b

private def targetT (n : Name) : Name :=
  match mapped.find? (·.1 == n) with
  | some (_,m) => m
  | none => `Kernel.Proofs.Direct.SlotModel.StackCopyX.Local ++ n

private partial def convertT (e : Expr) : Expr :=
  e.replace fun t =>
    match issueSite t with
    | some (c,ip,io,slot) =>
      let args := t.getAppArgs.map convertT
      match slot with
      | none =>
        let safe := mkLambda `sample .default (mkConst ``Sample) (mkConst ``InStack.nil)
        let tm := mkAppN (mkConst ``tameX_auto)
          #[args[ip]!,args[io]!,args[5]!,mkConst ``bool_true_rfl,mkConst ``mxField_rfl,
            mkConst ``bool_true_rfl]
        some (mkApp (mkApp (mkAppN (mkConst ``SCertX.issue) args) safe) tm)
      | some ti =>
        let tx := mkAppN (mkConst ``tameX_of_tame) #[args[ip]!,args[io]!,args[ti]!,mkConst ``bool_true_rfl]
        let ctor := if c == ``SCert.issue then ``SCertX.issue
          else if c == ``HighCert.ATrackTP.issue then ``HighCert.ATrackX.issue
          else ``HighCert.ATrackX.memory
        some (mkAppN (mkConst ctor) (args.set! ti tx))
    | none => none

private def replayT (env : Environment) (inl : Name → Bool) (e : Expr) : Expr :=
  (convertT (unfoldAll env inl e 64)).replace fun t => match t with
    | .const n us => if env.contains (targetT n) then some (mkConst (targetT n) us) else none
    | _ => none

private partial def recheckT (n : Name) : TamexDM Unit := do
  let env ← getEnv
  if env.contains (targetT n) then return
  match env.find? n with
  | some (.defnInfo d) =>
    unless (← mentionsM d.value) || (← mentionsM d.type) do return
    for dep in d.type.getUsedConstants ++ d.value.getUsedConstants do
      if inScope dep then
        unless isMapped dep do recheckT dep
    let env ← getEnv
    let type := replayT env (fun _ => false) d.type
    let value := replayT env (fun _ => false) d.value
    try
      addDecl (.defnDecl { name := targetT n, type, value, levelParams := d.levelParams, hints := d.hints, safety := d.safety })
    catch ex =>
      throwError "RX-skip recheck failed for definition {n}\n{ex.toMessageData}"
  | some (.thmInfo d) =>
    unless (← mentionsM d.type) do return
    if (← classify n) then return
    let st ← get
    let inl := fun m => (st.generic.find? m).getD false
    for dep in d.type.getUsedConstants ++ (unfoldAll env inl d.value 64).getUsedConstants do
      if inScope dep then
        unless isMapped dep do recheckT dep
    let env ← getEnv
    let type := replayT env inl d.type
    let value := replayT env inl d.value
    try
      addDecl (.thmDecl { name := targetT n, type, value, levelParams := d.levelParams })
    catch ex =>
      throwError "RX-skip recheck failed for {n}\n{ex.toMessageData}"
  | _ => return

elab "tamexd_read " id:ident : command => do
  let n := `Kernel.Proofs.Direct ++ id.getId
  discard <| liftCoreM ((recheckT n).run {})
  unless (← getEnv).contains (targetT n) do
    throwError "No RX-skip form produced for {n} (generic step lemma, or not a certificate)"

end Kernel.Proofs.Direct.SlotModel.StackCopy
