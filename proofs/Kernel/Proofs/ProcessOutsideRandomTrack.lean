import Kernel.Proofs.ProcessOutsideRandomStores

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

copy_replay Kernel.Proofs.OutsideRandom [
  Kernel.Proofs.Direct.SlotModel.StackCopy.PhysKeep =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.Keep,
  Kernel.Proofs.Direct.SlotModel.StackCopy.PhysKeep.stack_off =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.stack_off
] in Kernel.Proofs.Direct.SlotModel.StackCopy.PhysKeep.ofStack
  Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.silentKeep

namespace Kernel.Proofs.Direct.ProcessOutside.Random
open Lean Meta Elab Command
open SlotModel.StackCopy (PhysKeep)
set_option autoImplicit false

private def wider : CopyReplay.Substitution :=
  ⟨`Kernel.Proofs.OutsideRandom,
    (({} : NameMap Name).insert ``PhysKeep ``Clock.Keep).insert
      ``PhysKeep.stack_off ``Clock.stack_off⟩

private def extendStores (id : Name) (value : Expr) : MetaM Expr :=
  lambdaTelescope value fun xs body => do
    let low ← if id == `storeByte then
        mkAppM ``output #[xs[xs.size-3]!,xs[xs.size-2]!]
      else if id == `keyCycle then mkAppM ``stateWord #[xs[xs.size-2]!]
      else pure (mkConst ``counter)
    let bound ← instantiateMVars low
    let strong := body.replace fun t =>
      if t.isAppOfArity ``PhysKeep.store_data 6 then
        some (mkApp (mkAppN (mkConst ``store) t.getAppArgs) bound)
      else none
    unless strong.getUsedConstants.contains ``store do
      throwError "Expected a generator store in {id}"
    mkLambdaFVars xs strong

elab "outside_random_stores " ids:ident+ : command => do
  let src := `Kernel.Proofs.Direct.SlotModel.StackCopyS.Local ++
    `Kernel.Proofs.Direct.SlotModel.StackCopy.PhysX ++
    `Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun
  for id in ids do
    let name := src ++ id.getId
    let env ← getEnv
    let some (.thmInfo d) := env.find? name | throwError "Missing generator theorem {name}"
    let value ← liftTermElabM do
      let v ← extendStores id.getId d.value
      pure v
    liftCoreM (addDecl (.thmDecl {
      name := wider.dest ++ name
      type := wider.apply env d.type
      value := wider.apply env value
      levelParams := d.levelParams }))

outside_random_stores storeByte keyCycle keyReset invokeData invokeKey
end Kernel.Proofs.Direct.ProcessOutside.Random

copy_replay Kernel.Proofs.OutsideRandom [
  Kernel.Proofs.Direct.SlotModel.StackCopy.PhysKeep =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.Keep,
  Kernel.Proofs.Direct.SlotModel.StackCopy.PhysKeep.awayStack =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.awayStack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.PhysKeep.stack_off =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.stack_off,
  Kernel.Proofs.Direct.SlotModel.HighCert.stackPhysKeep_nmi =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.nmi,
  Kernel.Proofs.Direct.SlotModel.HighCert.stackPhysKeep_low =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.low,
  Kernel.Proofs.Direct.SlotModel.HighCert.stackPhysKeep_buffer =>
    Kernel.Proofs.Direct.ProcessOutside.Random.buffer,
  Kernel.Proofs.Direct.SlotModel.RandomRow.widen_phys =>
    Kernel.Proofs.Direct.ProcessOutside.Random.widen
] in Kernel.Proofs.Direct.SlotModel.RandomRow.bodyPaired
