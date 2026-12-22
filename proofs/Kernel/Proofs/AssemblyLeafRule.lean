import Lean
import Kernel.Proofs.AssemblyPhysicalLeaf

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open Lean Elab Command
open Kernel.Proofs.Registry
set_option autoImplicit false

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)

theorem widenStore {P : Addr → Prop} {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids P (Write.store a v).journal)
    (hi : a.toNat + n/8 ≤ 2^64)
    (miss : ∀ p, Window a.toNat (n/8) p → ¬ PassiveBytes p) :
    Avoids (Widen P) (Write.store a v).journal := by
  have away : Avoids PassiveBytes (Write.store a v).journal := .store old.1 miss hi
  exact ⟨old.1,fun p b mem h => Or.elim h (old.2 p b mem) (away.2 p b mem)⟩

private def widenProof (env : Environment) (src dst region : Name) (replacement : Expr) (e : Expr) : Expr :=
  let test := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  let sites := e.replace fun t =>
    if t.isAppOfArity ``PC.Mx.mark 5 then
      some (mkApp (mkAppN (mkConst ``PC.Avoid.markOther) t.getAppArgs) test)
    else if t.isAppOfArity ``PC.Site 1 && t.appArg!.isConstOf ``PC.Mx.Fixed then
      some (mkConst ``PC.Avoid.OtherSite)
    else none
  sites.replace fun t =>
    match t with
    | .const n us =>
      if n == region then some replacement
      else if n == ``PC.Avoid.Cert then some (mkConst ``PC.Avoid.OtherCert)
      else if src.isPrefixOf n then
        let out := n.replacePrefix src dst
        if env.contains out then some (.const out us) else none
      else none
    | _ => none

elab "leaf_replay " origin:ident " keeping " bytes:ident " for " ids:ident+ : command => do
  let dst ← getCurrNamespace
  for id in ids do
    let env ← getEnv
    let src := origin.getId ++ id.getId
    let name := dst ++ id.getId
    let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
    let widen := widenProof env origin.getId dst bytes.getId
      (mkApp (mkConst ``Widen) (mkConst bytes.getId))
    let type := widen d.type
    if type == d.type then throwError "Expected a different leaf certificate at {src}"
    liftCoreM (addDecl (.thmDecl { name, type, value := widen d.value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.NetRun.DenialVisit

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
open Direct Direct.NetRun.DenialVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false

abbrev Cert := LeafCert Journal.kept

leaf_replay Kernel.Proofs.Registry.PC.Journal keeping Kernel.Proofs.Registry.PC.Journal.kept for
  empty Cert.silent Cert.done Cert.bind Cert.weaken

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids (Widen Journal.kept) (Write.store a v).journal := by
  apply widenStore (Journal.above lo hi) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

end Kernel.Proofs.Registry.PC.PhysicalJournal

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open Lean Elab Command
open Kernel.Proofs.Registry
set_option autoImplicit false

private def journalOrigin := `Kernel.Proofs.Registry.PC.Journal
private def journalTarget := `Kernel.Proofs.Registry.PC.PhysicalJournal

private partial def replayJournal (dst : Name) (region : Expr) (src : Name) : CoreM Unit := do
  if !journalOrigin.isPrefixOf src then return
  let name := src.replacePrefix journalOrigin dst
  let env ← getEnv
  if env.contains name then return
  let some (.thmInfo d) := env.find? src | return
  if src != ``PC.Journal.empty &&
      !d.type.getUsedConstants.any (fun n => n == ``PC.Journal.Cert || n == ``PC.Site) then
    return
  for dep in d.value.getUsedConstants do
    replayJournal dst region dep
  let env ← getEnv
  let widen := widenProof env journalOrigin dst ``PC.Journal.kept region
  let type := widen d.type
  if type == d.type then return
  try
    addDecl (.thmDecl { name, type, value := widen d.value, levelParams := d.levelParams })
  catch ex =>
    throwError "Checking the physical journal at {src} failed\n{ex.toMessageData}"

elab "leaf_journal " id:ident : command => do
  let suffix := `Checked ++ id.getId
  let region := mkApp (mkConst ``Widen) (mkConst ``PC.Journal.kept)
  liftCoreM (replayJournal journalTarget region (journalOrigin ++ suffix))
  unless (← getEnv).contains (journalTarget ++ suffix) do
    throwError "Expected a registry journal certificate at {id.getId}"

private def replayAt (dst src : Name) : CommandElabM Unit := do
  let region := dst ++ `kept
  let env ← getEnv
  unless env.contains region && env.contains (dst ++ `Cert) do
    throwError "Expected kept and Cert in {dst}"
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  if journalOrigin.isPrefixOf src then
    liftCoreM (replayJournal dst (mkConst region) src)
    unless (← getEnv).contains (src.replacePrefix journalOrigin dst) do
      throwError "Expected a registry journal certificate at {src}"
  else
    unless d.type.getUsedConstants.contains ``PC.Journal.Cert do
      throwError "Expected a registry journal certificate at {src}"
    let name := dst ++ src.getString!.toName
    for dep in d.value.getUsedConstants do
      liftCoreM (replayJournal dst (mkConst region) dep)
    let widen := widenProof (← getEnv) journalOrigin dst ``PC.Journal.kept (mkConst region)
    liftCoreM (addDecl (.thmDecl { name, type := widen d.type, value := widen d.value, levelParams := d.levelParams }))

elab "leaf_journal_in " dst:ident id:ident : command =>
  replayAt dst.getId (journalOrigin ++ `Checked ++ id.getId)

elab "leaf_journal_at " dst:ident src:ident : command =>
  replayAt dst.getId src.getId

end Kernel.Proofs.Direct.NetRun.DenialVisit
