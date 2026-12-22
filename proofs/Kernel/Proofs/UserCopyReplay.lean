import Lean

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
set_option autoImplicit false

structure Substitution where
  dest : Name
  rules : NameMap Name

def Substitution.lookup (s : Substitution) (env : Environment) (n : Name) : Option Name :=
  match s.rules.find? n with
  | some dst => some dst
  | none =>
    let dst := s.dest ++ n
    if env.contains dst then some dst else none

structure Parameter where
  name : Name
  type : Expr
  arg : Expr
  fixed : NameSet

def Substitution.apply (s : Substitution) (env : Environment) (e : Expr)
    (param : Option Parameter := none) : Expr :=
  e.replace fun t => match t with
    | .const n us => (s.lookup env n).map fun m =>
      match param with
      | none => .const m us
      | some p => if p.fixed.contains n then .const m us else mkApp (.const m us) p.arg
    | _ => none

private def localName (n : Name) : Bool :=
  (`Kernel.Proofs).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private def translate (s : Substitution) (env : Environment) (param : Option Parameter)
    (type value : Expr) : Expr × Expr :=
  let ty := s.apply env type param
  let val := s.apply env value param
  match param with
  | none => (ty, val)
  | some p =>
    (mkForall p.name .implicit p.type (ty.abstract #[p.arg]),
     mkLambda p.name .implicit p.type (val.abstract #[p.arg]))

private partial def visit (s : Substitution) (param : Option Parameter) (n : Name) : StateRefT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let env ← getEnv
  if (s.lookup env n).isSome then return
  let some d := env.find? n | return
  let deps := match d with
    | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .thmInfo v => v.type.getUsedConstants
    | _ => #[]
  for c in deps do
    if localName c then visit s param c
  let env ← getEnv
  unless deps.any fun c => (s.lookup env c).isSome do return
  let name := s.dest ++ n
  try
    match d with
    | .defnInfo v =>
      let (type,value) := translate s env param v.type v.value
      addDecl (.defnDecl { name, levelParams := v.levelParams, type, value,
                           hints := v.hints, safety := v.safety })
    | .thmInfo v =>
      for c in v.value.getUsedConstants do
        if localName c then visit s param c
      let env ← getEnv
      let (type,value) := translate s env param v.type v.value
      addDecl (.thmDecl { name, levelParams := v.levelParams, type, value })
    | _ => pure ()
  catch ex =>
    throwError "Copy replay failed at {n}\n{ex.toMessageData}"

def run (s : Substitution) (roots : Array Name) (param : Option Parameter := none) : CoreM Unit := do
  for (src,dst) in s.rules do
    unless (← getEnv).contains src do throwError "Unknown replay source {src}"
    unless (← getEnv).contains dst do throwError "Unknown replay replacement {dst}"
  discard <| (roots.forM fun n => visit s param n).run {}
  for n in roots do
    unless (s.lookup (← getEnv) n).isSome do
      throwError "No affected theorem or definition found at {n}"

syntax copyReplayRule := ident " => " ident

elab "copy_replay " dst:ident " [" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table : NameMap Name := {}
  for r in rules.getElems do
    let src := r.raw[0].getId
    let tgt := r.raw[2].getId
    table := table.insert src tgt
  liftCoreM (run ⟨dst.getId, table⟩ (roots.map (·.getId)))

end Kernel.Proofs.CopyReplay
