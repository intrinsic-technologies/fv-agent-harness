import Kernel.Proofs.ChildAllocRows
import Kernel.Proofs.ChildAllocSeg

namespace Kernel.Proofs.Direct.ChildAlloc
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.VisitDescriptor
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 600000

theorem used_same {m n : Ram} (tab : Frame FsRun.TableBytes m n) (p : Fin 16) :
    Used n p ↔ Used m p := by
  have area := FsRun.TableBytes.pipe p
  unfold Used ChildRow.base
  rw [LoaderSpan.word32 tab (Transport.pipeAddr KernelLinkMap.pinned p.val)
    (fun j hj => area.byte j (by omega))]

theorem notChosen (a h : PlatformState) (U : Fin 16 → Prop) (ys : View)
    (tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external)
    (hU : ∀ p, U p → Used a.cpu.external p)
    (tabY : Frame FsRun.TableBytes h.cpu.external ys.ram) :
    ∀ q, KernelObjects.FdPipe.PipeCreate.firstPipe ys.ram 0 16 = some q →
      ∀ p : Fin 16, p.val = q → ¬ U p := by
  intro q found p eq used
  obtain ⟨_,_,zero,_⟩ := SlotModel.FsRun.Pipe2.firstPipe_some found
  have flag := (used_same (tabA.trans tabY) p).mpr (hU p used)
  have ld := PrepMap.load32 ys.ram (a := Transport.pipeAddr FsRun.lm p.val)
    (by have := FsRun.pipe_nat p.isLt; omega)
  change ramReadU32 ys.ram (Transport.pipeAddr FsRun.lm p.val) = 1 at flag
  rw [flag] at ld
  subst q
  unfold FsRun.Create.used at zero
  rw [zero] at ld
  exact absurd ld (by decide)

namespace Replay
open Lean Meta Elab Command

private def ff := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical
private def pf := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF
private def checked := `Kernel.Proofs.CopyTrack
private def here := `Kernel.Proofs.Direct.ChildAlloc

private def translated (env : Environment) (n : Name) : Option Name := Id.run do
  if n == ``SlotModel.FsRecovery.Close.UsedAt then return some ``Used

  if n == ``SlotModel.FsRecovery.Close.ReleaseP then return some ``Protect
  if n == ``Pipe2Physical.Pipe2Tick then return some ``Tick
  if n == ``Pipe2Physical.TameW then return some ``Tame
  if n == ``Pipe2Physical.pipe2TrackSegU then return some ``pipe2TrackSeg
  if n == ``SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF then return some ``Keep
  if n == checked ++ ff ++ `pipe2StackSeg then return some ``pipe2StackSeg
  if n == checked ++ ff ++ `Pipe2Seg.follow then return some ``follow
  if n == checked ++ ff ++ `Pipe2Seg.followAll then return some ``followAll
  if n == checked ++ ff ++ `Pipe2Seg.widen then return some ``widen
  if n == checked ++ pf ++ `copyReturnSF then return some (here ++ `Track ++ n)
  for (src,dst) in [(checked ++ ff,here), (checked ++ pf,checked ++ here ++ `Certs),
      (pf,here ++ `Certs)] do
    if src.isPrefixOf n then
      let name := n.replacePrefix src dst
      if env.contains name then return some name
  return none

private def bootArg (env : Environment) (n : Name) (arity : Nat) : Bool := Id.run do
  if !ff.isPrefixOf n || arity == 0 then return false
  let some d := env.find? n | return false
  let mut ty := d.type
  for _ in [1:arity] do
    unless ty.isForall do return false
    ty := ty.bindingBody!
  unless ty.isForall do return false
  return widenIndices ty.bindingDomain! != ty.bindingDomain! &&
    ty.bindingDomain!.isForall

private partial def changePlan (env : Environment) (e : Expr) : Expr :=
  (widenIndices e).replace fun t => do
    let .const n us := t.getAppFn | none
    if t.isConst then
      return .const (← translated env n) us
    if (translated env n).isNone && bootArg env n t.getAppNumArgs then
      return mkApp (changePlan env t.appFn!) (mkApp (mkConst ``boot) (changePlan env t.appArg!))
    none

private def scanProof (e : Expr) : MetaM Expr := do
  Meta.transform e (pre := fun t => do
    unless t.isLambda && t.bindingDomain!.isConstOf ``Nat && t.bindingBody!.isLambda do
      return .continue

    let found := t.bindingBody!.bindingDomain!.consumeMData
    unless found.isAppOfArity ``Eq 3 &&
        found.getAppArgs[1]!.consumeMData.isAppOf ``KernelObjects.FdPipe.PipeCreate.firstPipe do
      return .continue
    let ctx ← getLCtx
    let args ← #[`a,`h,`U,`ys,`tabA,`hU,`tabY].mapM fun name => do
      let some d := ctx.findFromUserName? name | throwError "Missing scan variable {name}"
      pure d.toExpr
    return .done (mkAppN (mkConst ``notChosen) args))

private def check (id : Name) : MetaM Unit := do
  let src := checked ++ ff ++ id
  let env ← getEnv
  let some (.thmInfo d) := env.find? src | throwError "Missing checked handler {src}"
  let v ← if id == `pipe2Tail then scanProof d.value else pure d.value
  let type := changePlan env d.type
  let value := changePlan env v
  try
    addDecl (.thmDecl { name := here ++ id, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "Rechecking the allocated rows in {src} failed\n{ex.toMessageData}"

set_option maxHeartbeats 8000000 in
run_cmd liftTermElabM do
  for id in [`pipe2Epi,`pipe2Tail,`pipe2Scans,`pipe2Access,`pipe2Body] do check id

end Replay

theorem fullPlan [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {i : Fin 16} {l : Nat} {x : View}
    (ctx : RunGuardCold.Fresh.Pipe2Ctx w e i a h x)
    (tab : Frame FsRun.TableBytes a.cpu.external h.cpu.external) :
    ∃ n, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig
      (FullGuarded (SlotModel.FsRecovery.Close.UsedAt a.cpu.external) w e sig b h) n l h
      (Pipe2Physical.Pipe2Done (SlotModel.FsRecovery.Close.UsedAt a.cpu.external) w e sig b i l h x) := by
  obtain ⟨n,path⟩ := pipe2Body (U := Used a.cpu.external) (b := b)
    (l := l) (sig := sig) ctx tab (fun _ hp => hp)
  exact ⟨n,CopyGuard.Caller.PlanCost.map path fun _ _ _ _ _ hit =>
    ⟨hit.1,fun p hp => hit.2 p ((used_same tab p).mp hp)⟩⟩

theorem allocation [Kernel.Proofs.NetworkConfig] : Allocation := by
  refine ⟨?_,fun cv span hit => rows cv span hit⟩
  intro w e sig b a h i l x ctx tab
  obtain ⟨n,path⟩ := fullPlan (b := b) (l := l) (sig := sig) ctx tab
  exact ⟨n,CopyGuard.Caller.PlanCost.map path fun _ _ _ _ _ hit => FullGuarded.guarded hit⟩

end Kernel.Proofs.Direct.ChildAlloc
