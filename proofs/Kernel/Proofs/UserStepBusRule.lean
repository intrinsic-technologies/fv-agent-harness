import Lean
import Kernel.Proofs.UserStepBusArmedNext

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86.UserProcess (CodeMap codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false

def ArmedEffect {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    (pre : X86.State σ → Prop) (code : CodeMap) (e : X86.State σ → X86Proofs.Effect) : Prop :=
  ∀ s, IRQ.Armed s → CodeIn code s → pre s → ∃ s',
    X86.Machine.step s translation events = some (.next s') ∧ IRQ.Armed s' ∧ (e s).Holds s s'

section Rule
open Lean Elab Command

private def generatedName (n : Name) : Name :=
  `Kernel.Proofs.Direct.UserStepBus.Lib ++ n

private def irqName (n : Name) : Name :=
  `Kernel.Proofs.Direct.IRQ.Library ++ n

private def structs : List (Name × Name) :=
  [(`Prelude.ExecutionReady, `Kernel.Proofs.Direct.IRQ.Quiet),
   (`X86Proofs.ReadyToStepCore, `Kernel.Proofs.Direct.IRQ.ArmedCore),
   (`X86Proofs.ReadyToStep, `Kernel.Proofs.Direct.IRQ.Armed)]

private def consts : List (Name × Name) :=
  [(`X86Proofs.StepEffect, `Kernel.Proofs.Direct.UserStepBus.ArmedEffect),
   (`X86Proofs.handleAsynchronousEvent_run, `Kernel.Proofs.Direct.IRQ.handle),
   (`X86Proofs.executionReady_of_fixedPart,
     `Kernel.Proofs.Direct.UserStepBus.quiet_of_fixedPart)]

private def touches (c : Name) : Bool :=
  (structs.lookup c).isSome || c == `X86Proofs.StepEffect

private def mapName (env : Environment) (n : Name) : Name := Id.run do
  if let some r := consts.lookup n then return r
  if let some r := structs.lookup n then return r
  if let .str base fld := n then
    if let some r := structs.lookup base then
      let f := Name.str r fld
      if env.contains f then return f
  if env.contains (generatedName n) then return generatedName n
  if env.contains (irqName n) then return irqName n
  return n

private def liftExpr (env : Environment) (e : Expr) : Expr :=
  e.replace fun x =>
    match x with
    | .const n us =>
      let r := mapName env n
      if r == n then none else some (.const r us)
    | .proj n i s =>
      match structs.lookup n with
      | some r => some (.proj r i (liftProjs s))
      | none => none
    | _ => none
where
  liftProjs (e : Expr) := e.replace fun x => match x with
    | .const n us => some (.const (mapName env n) us)
    | _ => none

private partial def recheck (name : Name) : CoreM Unit := do
  let env ← getEnv
  if mapName env name != name then return
  let some (.thmInfo d) := env.find? name | return
  if !d.type.getUsedConstants.any touches then return
  for dep in d.value.getUsedConstants do
    if let some (.thmInfo a) := env.find? dep then
      if a.type.getUsedConstants.any touches then
        recheck dep
  let env ← getEnv
  let type := liftExpr env d.type
  let value := liftExpr env d.value
  try
    addDecl (.thmDecl { name := generatedName name, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "While checking the armed rule for {name}\n{ex.toMessageData}"

elab "armed_rule " id:ident : command => do
  let n := id.getId
  liftCoreM (recheck n)
  unless (← getEnv).contains (generatedName n) do
    throwError "Expected a theorem about machine readiness at {n}"

end Rule

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}
  {e : PlatformEnv} {b : PlatformState}

theorem busStep_of_armedEffect {pre : BusCpu → Prop} {code : CodeMap}
    {eff : BusCpu → X86Proofs.Effect}
    (run : letI : Bindings := bindAt e b; letI := userFetchModel live i; ArmedEffect pre code eff)
    (ready : letI : Bindings := bindAt e b; letI := userFetchModel live i;
      IRQ.Armed (input e b))
    (hc : @CodeIn Uart.Bus _ (userLayout live i) code (input e b)) (hp : pre (input e b)) :
    ∃ t, BusStep e b t ∧
      (letI : Bindings := bindAt e b; letI := userFetchModel live i; IRQ.Armed t) ∧
      @Effect.Holds Uart.Bus _ (userLayout live i) (eff (input e b)) (input e b) t := by
  letI : Bindings := bindAt e b
  letI := userFetchModel live i
  obtain ⟨t,step,next,hold⟩ := run (input e b) ready hc hp
  exact ⟨t,step,next,hold⟩

end Kernel.Proofs.Direct.UserStepBus
