import Kernel.Proofs.ProcessOutRenameChecks

namespace Kernel.Proofs.Direct.ProcessOutside.RenameChecks
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Direct.ProcessRun (Regs)
open Direct.FsRun (RuntimeTables)
open SlotModel.FsRun.Rename
open SlotModel.FsRun.Paths (PathResultF callerUid)
open SlotModel.FsRun.Paths.Remove (deniedMask)
open Kernel.Proofs.KernelObjects.Ramfs (inoParent)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {x : View} {o : Nat}

theorem returned (h : Live rs m x) (pc : x.pc = 0x204b0e)
    (nb : x.regs[0] ≠ 0x4000000000000000) :
    ResolveWalk.Cert 7 x (Stop rs m) :=
  (Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Live.exit
    h pc nb).weaken fun _ => Stop.returned

theorem invalidReturn (h : Live rs m x) (pc : x.pc = 0x204bfb) :
    ResolveWalk.Cert (2+7) x (Stop rs m) :=
  (Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Live.invalid
    h pc).weaken fun _ => Stop.returned

theorem successReturn (h : Live rs m x) (pc : x.pc = 0x204d0c) :
    ResolveWalk.Cert (2+7) x (Stop rs m) :=
  (Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Live.succeed
    h pc).weaken fun _ => Stop.returned

theorem rootReturn (rt : RuntimeTables w n) :
    ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cac → x.regs[3] = (BitVec.ofNat 32 0).setWidth 64 →
      ResolveWalk.Cert (1+(3+(4+((2+(2+2))+(8+7))))) x (Stop rs m) :=
  fun x h ram pc bx =>
    (Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.rootStage
      rt x h ram pc bx).weaken fun _ => Stop.returned

def Destination (d : Nat) : Prop := 3 ≤ d ∧ d < 256

theorem checkedDestination {i : Fin 16} {d : Nat} (rt : RuntimeTables w n)
    (uid : callerUid i n ≠ 0) (hi : d < 256) (ok : deniedMask i n d &&& 3 = 0) :
    Destination d :=
  ⟨ProcessFiles.moveBound rt.boot.key uid ok,hi⟩

theorem boundedWalk (parents : ∀ p, p < 256 → (inoParent n p).toNat < 256) :
    ∀ fuel k c, k + fuel = 255 → Destination c →
      ∃ cost tgt, (tgt = 0x204bfb ∨ tgt = 0x204c2e) ∧ ∀ base x, Walk base o n k c x →
        ResolveWalk.Cert cost x (WalkDone base n tgt) :=
  fun fuel k c eq hd =>
    Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.walk
      parents fuel k c eq hd.2

open Lean Meta Elab Command Term

private def replay : CopyReplay.Substitution :=
  ⟨`Kernel.Proofs.OutRenameReplay,
    [(``NetRun.DenialVisit.Widen,``guarded),(``PathResultF,``Stop),
     (``Live.exit,``returned),(``Live.invalid,``invalidReturn),(``Live.succeed,``successReturn),
     (``rootStage,``rootReturn),(``moveTail,``beforeMove),(``putThenMove,``beforePut),
     (``walk,``boundedWalk)].foldl (fun (m : NameMap Name) p => m.insert p.1 p.2) {}⟩

private def destinationBinder (e : Expr) : Expr :=
  e.replace fun t =>
    match t with
    | .forallE name dom body bi =>
      if name.eraseMacroScopes == `hd && dom.isApp then
        some (.forallE name (mkApp (mkConst ``Destination) dom.appFn!.appArg!) body bi)
      else none
    | .lam name dom body bi =>
      if name.eraseMacroScopes == `hd && dom.isApp then
        some (.lam name (mkApp (mkConst ``Destination) dom.appFn!.appArg!) body bi)
      else none
    | _ => none

private def recordPermission (value : Expr) : TermElabM Expr := do
  Meta.transform value (pre := fun e => do
    unless e.isAppOfArity ``ancStage 13 do return .continue
    let args := e.getAppArgs
    for u in (← getLCtx) do
      unless u.userName.eraseMacroScopes == `uid do continue
      let partialProof ← mkAppM ``checkedDestination #[args[12]!,u.toExpr,args[9]!]
      let .forallE _ goal _ _ ← inferType partialProof | throwError "Expected directory test"
      for hyp in (← getLCtx) do
        if ← isDefEq hyp.type goal then
          return .done (mkAppN e.getAppFn (args.set! 9 (mkApp partialProof hyp.toExpr)))
    throwError "Missing the new parent's write and search permission at the ancestor check")

elab "rename_stages " ids:ident+ : command => liftTermElabM do
  for id in ids do
    let env ← getEnv
    let src := `Kernel.Proofs.Direct.SlotModel.FsRun.Rename ++ id.getId
    let some (.thmInfo th) := env.find? src | throwError "Expected a rename theorem at {src}"
    let name := replay.dest ++ src
    let proof ← if src == ``checksStage then recordPermission th.value else pure th.value
    let translate := fun e =>
      let result := replay.apply env e
      if src == ``checksStage || src == ``Resolved.route then result else destinationBinder result
    let type := translate th.type
    let value := translate proof
    try
      addDecl (.thmDecl { name, type, value, levelParams := th.levelParams })
    catch ex =>
      throwError "Rechecking {src} failed\n{ex.toMessageData}"

rename_stages childStage targetStage kindStage ancStage checksStage Resolved.route

theorem untilStore {i : Fin 16} {z : View} (h : Resolved i rs m z) (rt : RuntimeTables w m)
    (uid : callerUid i m ≠ 0) : ∃ cost, ResolveWalk.Cert cost z (Stop rs m) :=
  Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Resolved.route h rt uid

end Kernel.Proofs.Direct.ProcessOutside.RenameChecks
