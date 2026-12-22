import Kernel.Proofs.ProcessSwitchDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.RetryOwner
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Assembly.Slice (PeerFrame)
open SlotModel.Schedule (stateWord owner retrySp)
open SlotModel.FaultDispatch (RetryReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option pp.structureInstances false

def WithOwner (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Option (Fin 16)) (ret : Addr) (idle flag : Bool)
    (nr : Addr) (j : Nat) (a : PlatformState) (m l : Nat) (y : PlatformState) : Prop :=
  ParkReturn w e sig b u ret idle flag nr j a m l y ∧ owner y.cpu.external = owner a.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a y : PlatformState} {u : Option (Fin 16)} {ret nr : Addr} {idle flag : Bool}
  {j l m : Nat}

theorem ofEffects
    (facts : ParkFacts w e sig b u ret flag j a)
    (history : Span e sig (ParkTick w e sig b) j a l y) (elapsed : j + m ≤ l)
    (returned : RetryReturn w e (retrySp idle) a y)
    (prior : UserRun.Prior sig l y)
    (mxcsr : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR y.cpu.MXCSR)
    (preserved : ∀ v, Transport.live ProcessRun.lm a v →
      PeerFrame v a.cpu.external y.cpu.external)
    (state : ∀ v, stateWord y.cpu.external v = stateWord a.cpu.external v ∨
      (nr = 24 ∧ stateWord a.cpu.external v = 3 ∧ stateWord y.cpu.external v = 0))
    (effects : ParkEffects w a y)
    (origin : ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState y) ∨
      (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e y)) :
    WithOwner w e sig b u ret idle flag nr j a m l y := by
  exact ⟨ParkReturn.ofEffects facts history elapsed returned prior mxcsr preserved state effects origin,
    effects.owned⟩

section
open Lean Elab Command

private def replay (roots : List Name) : CoreM Unit := do
  let rename := fun (n : Name) =>
    if n == ``RunGuardCold.ParkReturn then ``WithOwner
    else if n == ``RunGuardCold.ParkReturn.ofEffects then ``ofEffects
    else if roots.contains n then n.replacePrefix `Kernel.Proofs.Direct.SlotModel
      `Kernel.Proofs.Direct.ProcessSwitch.RetryOwner
    else n
  for name in roots do
    let env ← getEnv
    let some (.thmInfo th) := env.find? name | throwError "Missing callback theorem {name}"
    let rewrite := fun (e : Expr) => e.replace fun
      | .const n us =>
        let r := rename n
        if r != n && env.contains r then some (.const r us) else none
      | _ => none
    let type := rewrite th.type
    if type == th.type then throwError "Expected a parked return in {name}"
    addDecl (.thmDecl { name := rename name, type, value := rewrite th.value, levelParams := th.levelParams })

run_cmd liftCoreM (replay [
  ``SlotModel.SysTransition.readParkCaseTypedS0IO,
  ``SlotModel.SysTransition.writeParkCaseTypedS0IO,
  ``SlotModel.VectorIO.readvParkCaseS0IO,
  ``SlotModel.VectorIO.Writev.writevParkCaseS0IO,
  ``SlotModel.SysTransition.waitParkReturn,
  ``SlotModel.SysTransition.waitParkCaseTypedSKeep,
  ``SlotModel.SysTransition.waitRetryZeroLogged,
  ``SlotModel.Borrow.Poll.pollParkReturn,
  ``SlotModel.Borrow.Poll.Stage.finishReap,
  ``SlotModel.Borrow.Poll.pollStrongZeroDeniedXZR,
  ``SlotModel.Borrow.Poll.pollStrongZeroNicXZR,
  ``SlotModel.Borrow.Poll.pollStrongZeroXZR,
  ``SlotModel.Borrow.Poll.pollStrongNonzeroSR,
  ``SlotModel.Borrow.Poll.pollStrongSlotSR])

end

end Kernel.Proofs.Direct.ProcessSwitch.RetryOwner
