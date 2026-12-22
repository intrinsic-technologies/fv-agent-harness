import Harness.Spec.Tools.WorkspaceRefinement
import Harness.Proofs.CallbackWiring
import Harness.Proofs.ConfinementAll
import Harness.Proofs.MultiTurnReplay
import Harness.Proofs.Release.EndToEnd
import Harness.Proofs.ToolsProvenance
import Harness.Proofs.ToolsBinary

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.Unified

open Harness.Spec.Runtime Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open X86.Machine _root_.JobChannel.Harness KernelRamfs
open _root_.JobChannel.Harness.Workspace (Scenario Initial Attribution)
open Disclosure hiding sent
open JobChannel.Direct (counted distance)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {ρ σ : Type} {d : Device.Driver σ} {tls : Engine ρ AppInput}
  {z : ρ} {x : Session} {log : Pipes.Tape}

noncomputable def controllerPrelude (run : HarnessCompiledSession d tls z x log)
    (image : x.run.world.elfController = Controller.Built.image x.edition) : Nat :=
  Classical.choose (endToEndComposition run image).2.2.2

variable {w : WorkspaceRun}

structure UnifiedSession (d : Device.Driver σ) (tls : Engine ρ AppInput) (z : ρ)
    (x : Session) (log : Pipes.Tape) (w : WorkspaceRun) : Prop where
  run : HarnessCompiledSession d tls z x log
  image : x.run.world.elfController = Controller.Built.image x.edition
  walk : ∃ cpu signals,
    Gate.Steps (Core.start x.run x.start x.edition) cpu (controllerPrelude run image) ∧
    CompiledWalk x.run x.start log x.steps 0 cpu signals
  auth : Authenticated x.trace.receipts w.server
  trace : KernelTraceRefines x.run x.start (x.start+x.steps) w.init (w.requests x) w.ops

theorem sessionOfWalk (o : Low.Ordinary x.run) (boot : FirstCutBundle x.run x.start x.outcome)
    (service : ServiceSteps x.run x.start x.steps x.edition x.trace log)
    (inputs : Device.Inputs d x.run x.start x.steps log (Privacy.pulses tls z x.tape))
    (image : x.run.world.elfController = Controller.Built.image x.edition)
    (auth : Authenticated x.trace.receipts w.server)
    (trace : KernelTraceRefines x.run x.start (x.start+x.steps) w.init (w.requests x) w.ops)
    {cpu : Core.CPU} {signals : List CoreTransfer.Signal}
    (walk : CompiledWalk x.run x.start log x.steps 0 cpu signals)
    (entry : Gate.Steps (Core.start x.run x.start x.edition) cpu
      (controllerPrelude (d := d) (tls := tls) (z := z) (log := log) (x := x)
        ⟨o,boot,walk.series,service,inputs⟩ image)) :
    UnifiedSession d tls z x log w :=
  ⟨⟨o,boot,walk.series,service,inputs⟩,image,⟨cpu,signals,entry,walk⟩,auth,trace⟩

private theorem keyIsolation (h : UnifiedSession d tls z x log w) : KeyIsolation x w.ops := by
  obtain ⟨stable,excluded,last⟩ := h.trace.hostKey
  obtain ⟨names,boot,steps,_,_,inv,_⟩ := h.trace.cert
  refine ⟨?_,excluded,fun _ pos => secretHostKey_isolated inv rfl pos,last⟩
  intro pre sub
  exact ⟨fun _ pos => secretHostKey_isolated (kernelPrefixes boot steps sub).inv rfl pos,stable pre sub⟩

structure SystemResult (d : Device.Driver σ) (tls : Engine ρ AppInput) (z : ρ)
    (x : Session) (log : Pipes.Tape) (w : WorkspaceRun) (prelude : Nat) : Prop where
  quiet : x.run.signals = noSignals
  covered : x.run.Covered x.clock
  interruptible : ∀ (r : KernelRun) (i : Nat), r.Covered (i+1) → NetworkStep r i
  replay : Core.Replay x.run x.start x.steps x.edition prelude log
  integrity : Integrity x w.server
  commands : CommandOrigins x w.server
  origins : ToolOrigins x.run x.start x.steps x.app w.server w.init w.scenario w.fuel w.stop
  binary : w.ops.map KernelOp.request =
    (ToolsBinary.main w.scenario w.fuel (Pipes.taken x.run x.start x.steps .command)).take w.stop
  effects : KernelToolEffects x.run x.start x.steps x.app w.server
    w.init w.scenario w.fuel w.stop w.ops
  reads : PhysicalReads x w
  key : KeyIsolation x w.ops
  prefixes : ∀ i ≤ x.clock, Prefix d tls z x i
  pipes : ∀ i ≤ x.steps, ∀ lane,
    Pipes.sent x.run x.start i lane = Pipes.issued log i lane ∧
    Pipes.taken x.run x.start i lane = Pipes.acquired log i lane ∧
    Pipes.taken x.run x.start i lane <+: Pipes.sent x.run x.start i lane
  lifecycle : LifecycleSafety x.run x.start x.outcome
  atObservation : Lifecycle x.run x.start (fun j => j = x.clock) →
    Low.Channel.GlobalConfinement (x.run.state x.clock).cpu.external

theorem unifiedSystem (h : UnifiedSession d tls z x log w) :
    SystemResult d tls z x log w (controllerPrelude h.run h.image) := by
  have all := endToEndComposition h.run h.image
  obtain ⟨cpu,signals,entry,walk⟩ := h.walk
  have replay := walk.toReplay entry
  have integrity := (Classical.choose_spec all.2.2.2).2 replay w.server h.auth
  have tr : KernelTraceRefines x.run x.start (x.start+x.steps) w.init
      (Workspace.cut w.scenario (commandsAt x.run x.start x.steps w.fuel) w.stop) w.ops := h.trace
  have effects := kernelToolEffects_refined integrity.flow integrity.protocol h.auth tr
  have lifecycle := globalConfinement_preserved_allLifecycle h.run.ordinary all.2.2.1.first
  have length : (Privacy.pulses tls z x.tape).length = x.clock := (tls.length _ _ _).trans x.length
  have covered : x.run.Covered x.clock := h.run.inputs.covered.mono (Nat.le_of_eq length.symm)
  refine ⟨h.run.ordinary.clear,covered,h.run.ordinary.booted.step,
    replay,integrity,?_,effects.origins,?_,effects,?_,keyIsolation h,all.1,all.2.1,
    lifecycle,lifecycle.atCut⟩
  · intro j v found
    exact integrity.commandByteOrigin h.auth found
  · rw [ToolsBinary.main_eq]
    exact tr.driven
  · intro j p lo hi syscall read
    exact kernelRead_origin integrity.flow integrity.protocol h.auth tr lo hi syscall read

variable {zs : List ρ} {k n : Nat} {f g : ρ → Session}

def UnifiedTrials (d : Device.Driver σ) (tls : Engine ρ AppInput) (coins : List ρ)
    (n : Nat) (f : ρ → Session) :=
  ∀ z ∈ coins, n ≤ (f z).clock ∧ ∃ log w, UnifiedSession d tls z (f z) log w

theorem UnifiedTrials.compiled (h : UnifiedTrials d tls zs n f) :
    HarnessCompiledTrials d tls zs n f := by
  intro coin mem
  obtain ⟨bound,log,_,session⟩ := h coin mem
  exact ⟨bound,log,session.run⟩

theorem unifiedPrivacy (left : UnifiedTrials d tls zs n f)
    (right : UnifiedTrials d tls zs n g)
    (sim : Engine ρ Shape) (test : Privacy.Observer) (le : k ≤ n) :
    Privacy.Authorized zs (inputs f k) ∧ Privacy.Authorized zs (inputs g k) ∧
    distance zs (test ∘ view f k) (test ∘ view g k) ≤
      cost zs tls sim (inputs f k) (Privacy.watch d test) +
      cost zs tls sim (inputs g k) (Privacy.watch d test) +
      counted zs (difference (inputs f k) (inputs g k)) ∧
    ((∀ z ∈ zs, (inputs f k z).map shape = (inputs g k z).map shape) →
      distance zs (test ∘ view f k) (test ∘ view g k) ≤
        cost zs tls sim (inputs f k) (Privacy.watch d test) +
        cost zs tls sim (inputs g k) (Privacy.watch d test)) := by
  have general := endToEndPrivacy left.compiled right.compiled sim test le
  exact ⟨general.1,general.2.1,general.2.2,
    matchedShapePrivacy left.compiled right.compiled sim test le⟩

set_option pp.proofs true

end JobChannel.HTTPS.Agent.Unified
