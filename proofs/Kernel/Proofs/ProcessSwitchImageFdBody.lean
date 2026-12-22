import Kernel.Proofs.ProcessSwitchImageFdTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Fd.Pipe
open Lean Meta Elab Command
open SlotModel.VisitDescriptor
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def sourceNs := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical
private def targetNs := `Kernel.Proofs.Direct.ProcessSwitch.Fd.Pipe
private def stages : List Name := [`pipe2Epi, `pipe2Tail, `pipe2Scans, `pipe2Access, `pipe2Body]

private def atCaller (i e : Expr) : Expr :=
  e.replace fun t => do
    if let .app (.const n us) cfg := t then
      if n == ``Pipe2Physical.Pipe2Tick then return mkApp2 (mkConst ``Tick us) cfg i
      if n == ``Pipe2Physical.TameW then return mkApp2 (mkConst ``Copy us) cfg i
      if n == ``Pipe2Physical.Pipe2Seg.follow then return mkApp2 (mkConst ``follow us) cfg i
      if n == ``Pipe2Physical.Pipe2Seg.followAll then return mkApp2 (mkConst ``followAll us) cfg i
      if n == ``Pipe2Physical.Pipe2Seg.widen then return mkApp2 (mkConst ``widen us) cfg i
    let .const n us := t | none
    if n == ``Pipe2Physical.pipe2TrackSeg then return mkConst ``track us
    if n == ``Pipe2Physical.pipe2StackSeg then return mkConst ``stack us
    for stage in stages do
      if n == (sourceNs ++ stage) then return mkConst (targetNs ++ stage) us
    none

private def recheck (stage : Name) : MetaM Unit := do
  let src := sourceNs ++ stage
  let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing pipe2 proof {src}"
  forallTelescope d.type fun xs result => do
    let mut slot : Option Expr := none
    for x in xs do
      if (← x.fvarId!.getUserName) == `i then slot := some x
    let some caller := slot | throwError "Missing caller of {src}"
    addDecl (.thmDecl {
      name := targetNs ++ stage
      levelParams := d.levelParams
      type := ← mkForallFVars xs (atCaller caller result)
      value := ← mkLambdaFVars xs (atCaller caller (d.value.beta xs)) })

run_cmd liftTermElabM do
  for stage in stages do recheck stage

end Kernel.Proofs.Direct.ProcessSwitch.Fd.Pipe
