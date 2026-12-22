import Kernel.Proofs.ProcRecoveryColdLow

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem directPresent {n : Nat} {x : View} {Q : View → Prop}
    (h : Guard n x Q) (p : Present x.ram) : Guard n x (fun y => Q y ∧ Present y.ram) := by
  induction h with
  | done q => exact .done ⟨q,p⟩
  | @issue _ u _ _ op st ip g safe _ ih =>
    exact .issue st ip g safe fun sample => ih sample fun a ha =>
      effectBacked u (op.eval u sample) a (p a ha)

namespace Paths
open Lean Elab Command

private def src := `Kernel.Proofs.Direct.ProcRecovery
private def loader := `Kernel.Proofs.Direct.RoleLoader
private def high := `Kernel.Proofs.Direct.ProcRecovery.Cold.High
private def low := `Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold
private def track := `Kernel.Proofs.Direct.HighCert.PublicTrack
private def guarded := `Kernel.Proofs.Registry.PC.High.Guard

private def owned (n : Name) :=
  src.isPrefixOf n || loader.isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private def checked (n : Name) :=
  if src.isPrefixOf n then n.replacePrefix src high
  else if loader.isPrefixOf n then n.replacePrefix loader (high ++ `Stack)
  else high ++ `Local ++ n

private def instruction (n : Name) :=
  if src.isPrefixOf n then n.replacePrefix src low
  else if loader.isPrefixOf n then n.replacePrefix loader (low ++ `Library.RoleLoader)
  else low ++ `Local ++ n

private def lookup (env : Environment) (n : Name) : Option Name := do
  if n == ``Direct.Cert then return ``Guard
  if n == ``Direct.Cert.done then return ``Guard.done
  if n == ``Direct.Cert.bind then return low ++ `bind
  if n == ``Direct.Cert.weaken then return low ++ `Library.Cert.weaken
  if n == ``ProcRecovery.Header.accepted then return ``Cold.accepted
  if n == ``ProcRecovery.directPresent then return ``Cold.directPresent
  if n == track then return guarded
  if n == track ++ `done then return guarded ++ `done
  if track.isPrefixOf n then
    let api := n.replacePrefix track (high ++ `Rules)
    if env.contains api then return api
  guard (owned n)
  if env.contains (checked n) then return checked n
  if env.contains (instruction n) then return instruction n
  none

private def translateTerm (env : Environment) (e : Expr) :=
  e.replace fun t => match t with
    | .const n us => (lookup env n).map fun m => mkConst m us
    | _ => none

private partial def verify (n : Name) : CoreM Unit := do
  let env ← getEnv
  if !owned n || (lookup env n).isSome then return
  let some (.thmInfo d) := env.find? n | return
  unless d.type.getUsedConstants.contains track do return
  for dep in d.value.getUsedConstants do
    if owned dep then verify dep
  let env ← getEnv
  let type := translateTerm env d.type
  let value := translateTerm env d.value
  try
    addDecl (.thmDecl {name := checked n, type, value, levelParams := d.levelParams})
  catch ex =>
    throwError "ELF guarded path check failed for {n}\n{ex.toMessageData}"

elab "elf_path " id:ident : command => do
  let n := `Kernel.Proofs.Direct ++ id.getId
  liftCoreM (verify n)
  unless (← getEnv).contains (checked n) do
    throwError "Expected a guarded loader path at {n}"

end Paths
end Kernel.Proofs.Direct.ProcRecovery.Cold
