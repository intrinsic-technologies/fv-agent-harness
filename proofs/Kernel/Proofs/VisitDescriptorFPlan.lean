import Kernel.Proofs.VisitDescriptorFSeg

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.FFresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (Pipe2Keep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Pipe2Mid (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (h : PlatformState) (x u : View) (l0 : Nat)
    (c0 : PlatformState) : Prop where
  seg : Pipe2Seg U w e sig b l h l0 c0
  keep : Frame (Pipe2Keep i) h.cpu.external c0.cpu.external
  recs : Frame FsRun.Records h.cpu.external c0.cpu.external
  words : Direct.UserCopy.Words 0x123fee8 0x200cae u (view c0).ram
  saves : KeepsRegs [0] x.regs u.regs

structure Pipe2Done (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (h : PlatformState) (x : View) (l2 : Nat)
    (c : PlatformState) : Prop where
  seg : Pipe2Seg U w e sig b l h l2 c
  pc : (view c).pc = 0x200cae
  sp : (view c).regs[4] = 0x123ff20
  bx : (view c).regs[3] = x.regs[3]
  r15 : (view c).regs[15] = x.regs[15]
  keep : Frame (Pipe2Keep i) h.cpu.external c.cpu.external
  files : FsRun.RuntimeTables w h.cpu.external → FsRun.RuntimeTables w c.cpu.external
  rax : (view c).regs[0] = 0xffffffffffffffea ∨ (view c).regs[0] = 0xfffffffffffffff2 ∨
    (view c).regs[0] = 0xffffffffffffffe8 ∨ (view c).regs[0] = 0
  tab : FsRun.SameChannels h.cpu.external c.cpu.external ∨
    SlotModel.FsRun.Pipe2.Made i h.cpu.external c.cpu.external

open Lean Meta Elab Command Term

private def freshNs := `Kernel.Proofs.Direct.RunGuardCold.Fresh
private def dstNs := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.FFresh
private def oldNs := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh
private def pipeNs := `Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
private def pipeDst := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF
private def xLocal := `Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2

private def table : List (Name × Name) := [
  (``SlotModel.StackCopy.SCert, ``SlotModel.StackCopy.SCertX),
  (``SlotModel.HighCert.ATrackTP, ``SlotModel.HighCert.ATrackS),
  (``SlotModel.SysTransition.ParkKeep, ``SlotModel.SysTransition.PhysKeep),
  (pipeNs ++ `accessK, xLocal ++ `accessK),
  (pipeNs ++ `accessFailK, xLocal ++ `accessFailK),
  (pipeNs ++ `epilogueK, xLocal ++ `epilogueK),
  (pipeNs ++ `copyReturnP, `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2.copyReturnS),
  (freshNs ++ `pipe2StackSeg, oldNs ++ `pipe2StackSeg),
  (freshNs ++ `pipe2TrackSeg, oldNs ++ `pipe2TrackSeg)]

private def auxiliary (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof" || s.startsWith "_simp" || s.startsWith "_aux"
  | _ => false

private def target (env : Environment) (n : Name) : Option Name := Id.run do
  if auxiliary n then return none
  for (a, b) in table do
    if a == n && env.contains b then return some b
  let cands : List Name :=
    if freshNs.isPrefixOf n then [n.replacePrefix freshNs dstNs]
    else if pipeNs.isPrefixOf n then [n.replacePrefix pipeNs pipeDst]
    else []
  for c in cands do
    if env.contains c then return some c
  return none

private def filterRegion (P : Expr) : Expr :=
  let addr := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  .lam `p addr (mkApp2 (mkConst ``Or) (.app (P.liftLooseBVars 0 1) (.bvar 0))
    (mkApp3 (mkConst ``Kernel.Proofs.Direct.Window) (mkRawNatLit 0x62a9c0) (mkRawNatLit 22) (.bvar 0))) .default

private partial def rewrite (env : Environment) (e : Expr) : Expr :=
  e.replace fun t =>
    if t.getAppFn.isConstOf ``Registry.PC.Avoid.Cert && 1 ≤ t.getAppNumArgs then
      let args := t.getAppArgs
      some (mkAppN (mkConst ``Registry.PC.Avoid.OtherCert)
        (#[mkApp (mkConst ``NetRun.DenialVisit.Widen) (filterRegion (rewrite env args[0]!))] ++
          (args.extract 1 args.size).map (rewrite env)))
    else
    match t with
    | .const n us => (target env n).map fun m => .const m us
    | .proj s i v =>
      match target env s with
      | some s' => some (.proj s' i (rewrite env v))
      | none => none
    | _ => none

private partial def replay (seen : IO.Ref NameSet) (n : Name) : CoreM Unit := do
  unless freshNs.isPrefixOf n do return
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  let env ← getEnv
  let dst := n.replacePrefix freshNs dstNs
  if env.contains dst || (target env n).isSome then return
  let some info := env.find? n | return
  for d in info.type.getUsedConstants do replay seen d
  let type := rewrite (← getEnv) info.type
  let value? : Option Expr := match info with
    | .thmInfo d => some d.value
    | .defnInfo d => some d.value
    | _ => none
  if let .thmInfo _ := info then
    if type == info.type then return
  if let some v := value? then
    for d in v.getUsedConstants do replay seen d
  let env ← getEnv
  match info with
  | .thmInfo d =>
    try
      addDecl (.thmDecl { name := dst, type, value := rewrite env d.value, levelParams := d.levelParams })
    catch ex =>
      throwError "Rechecking {n} failed\n{ex.toMessageData}"
  | .defnInfo d =>
    let value := rewrite env d.value
    if type == d.type && value == d.value then return
    try
      let decl : DefinitionVal :=
        { name := dst, type, value, levelParams := d.levelParams, hints := d.hints, safety := d.safety }
      addDecl (.defnDecl decl)
    catch ex =>
      throwError "Rechecking {n} failed\n{ex.toMessageData}"
  | _ =>
    if type == info.type then return
    throwError "Declaration {n} needs a counterpart in {dstNs}"

elab "pipe2f_body_replay " ids:ident+ : command => liftCoreM do
  let seen ← IO.mkRef ({} : NameSet)
  for id in ids do
    replay seen (freshNs ++ id.getId)
    unless (← getEnv).contains (dstNs ++ id.getId) do
      throwError "Expected a body plan at {freshNs ++ id.getId}"

set_option maxHeartbeats 2000000 in
pipe2f_body_replay pipe2Body

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.FFresh
