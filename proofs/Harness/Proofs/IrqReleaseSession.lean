import Harness.Proofs.IrqReleaseSafety
import Harness.Proofs.IrqReleaseWalk
import Harness.Proofs.Release.Unified

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.Unified

open Harness.Spec.Runtime Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions
open X86.Machine _root_.JobChannel.Harness KernelRamfs
open Disclosure hiding sent
open JobChannel.Direct (counted distance)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {ρ σ : Type} {d : Device.Driver σ} {tls : Engine ρ AppInput}
  {z : ρ} {x : Session} {log : Pipes.Tape} {w : WorkspaceRun}

noncomputable def scheduledPrelude (x : Session)
    (image : x.run.world.elfController = Controller.Built.image x.edition) : Nat :=
  Classical.choose (Core.controller image x.start)

structure ScheduledRun (d : Device.Driver σ) (tls : Engine ρ AppInput) (z : ρ)
    (x : Session) (log : Pipes.Tape) : Prop where
  first : FirstCutBundle x.run x.start x.outcome
  service : ServiceSteps x.run x.start x.steps x.edition x.trace log
  inputs : Device.Inputs d x.run x.start x.steps log (Privacy.pulses tls z x.tape)
  image : x.run.world.elfController = Controller.Built.image x.edition
  journal : Pipes.Checked x.run x.start log x.steps
  walk : ∃ cpu signals,
    Gate.Steps (Core.start x.run x.start x.edition) cpu (scheduledPrelude x image) ∧
    Core.Walk log x.steps 0 cpu signals

theorem ScheduledRun.trial (h : ScheduledRun d tls z x log) (kernel : Kernel) :
    Trial d tls z x :=
  ⟨⟨h.first.first,h.service.client h.journal⟩,h.inputs.controlled kernel h.journal⟩

theorem ScheduledRun.integrity (h : ScheduledRun d tls z x log) {server : ProviderLog}
    (auth : Authenticated x.trace.receipts server) :
    Integrity x server := by
  have replay : Core.Replay x.run x.start x.steps x.edition (scheduledPrelude x h.image) log :=
    h.walk
  have boundary : Boundary x := ⟨h.first.first,h.service.client h.journal⟩
  have projection := replay.project h.journal
  exact boundary.integrity ⟨h.journal.frames.keep,projection,auth⟩
    ((Classical.choose_spec (Core.controller h.image x.start)).2 _ projection)

structure ScheduledSystem (d : Device.Driver σ) (tls : Engine ρ AppInput) (z : ρ)
    (x : Session) (log : Pipes.Tape) (w : WorkspaceRun) (prelude : Nat) : Prop where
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
  passive : ∀ i < x.steps, (log i).passive = true → Low.NoIssue x.run (x.start+i)

theorem scheduledSystem (kernel : Kernel) (run : ScheduledRun d tls z x log)
    (auth : Authenticated x.trace.receipts w.server)
    (tr : KernelTraceRefines x.run x.start x.clock w.init (w.requests x) w.ops) :
    ScheduledSystem d tls z x log w (scheduledPrelude x run.image) := by
  have integrity := run.integrity auth
  change KernelTraceRefines x.run x.start (x.start+x.steps) w.init
    (Workspace.cut w.scenario (commandsAt x.run x.start x.steps w.fuel) w.stop) w.ops at tr
  have effects := kernelToolEffects_refined integrity.flow integrity.protocol auth tr
  have length : (Privacy.pulses tls z x.tape).length = x.clock := (tls.length _ _ _).trans x.length
  have covered : x.run.Covered x.clock := run.inputs.covered.mono (Nat.le_of_eq length.symm)
  refine ⟨covered,kernel.step,run.walk,integrity,?_,effects.origins,?_,effects,?_,?_,
    fun _ => (run.trial kernel).prefix kernel,?_,run.journal.privateSteps⟩
  · intro j v found
    exact integrity.commandByteOrigin auth found
  · rw [ToolsBinary.main_eq]
    exact tr.driven
  · intro j p lo hi syscall read
    exact kernelRead_origin integrity.flow integrity.protocol auth tr lo hi syscall read
  · obtain ⟨stable,excluded,last⟩ := tr.hostKey
    obtain ⟨_,boot,steps,_,_,inv,_⟩ := tr.cert
    refine ⟨?_,excluded,fun _ pos => secretHostKey_isolated inv rfl pos,last⟩
    intro pre sub
    exact ⟨fun _ pos => secretHostKey_isolated (kernelPrefixes boot steps sub).inv rfl pos,stable pre sub⟩
  · intro i le lane
    have cut := run.journal.cut le
    exact ⟨cut.issued_eq lane,cut.acquired_eq lane,(cut.frames.account lane).2.1⟩

def ScheduledTrials (d : Device.Driver σ) (tls : Engine ρ AppInput) (coins : List ρ)
    (n : Nat) (f : ρ → Session) :=
  ∀ z ∈ coins, n ≤ (f z).clock ∧ ∃ log, ScheduledRun d tls z (f z) log

variable {zs : List ρ} {n : Nat} {f g : ρ → Session}

theorem ScheduledTrials.sampled (h : ScheduledTrials d tls zs n f) (kernel : Kernel) :
    Sampled d tls zs n f := by
  intro z hz
  obtain ⟨bound,_,run⟩ := h z hz
  exact ⟨bound,run.trial kernel⟩

def ScheduledPrivacy (d : Device.Driver σ) (tls : Engine ρ AppInput) :=
  ∀ {zs : List ρ} {k n : Nat} {f g : ρ → Session},
    ScheduledTrials d tls zs n f → ScheduledTrials d tls zs n g →
    ∀ (sim : Engine ρ Shape) (test : Privacy.Observer), k ≤ n →
    Privacy.Authorized zs (inputs f k) ∧ Privacy.Authorized zs (inputs g k) ∧
    distance zs (test ∘ view f k) (test ∘ view g k) ≤
      cost zs tls sim (inputs f k) (Privacy.watch d test) +
      cost zs tls sim (inputs g k) (Privacy.watch d test) +
      counted zs (difference (inputs f k) (inputs g k)) ∧
    ((∀ u ∈ zs, (inputs f k u).map shape = (inputs g k u).map shape) →
      distance zs (test ∘ view f k) (test ∘ view g k) ≤
        cost zs tls sim (inputs f k) (Privacy.watch d test) +
        cost zs tls sim (inputs g k) (Privacy.watch d test))

theorem scheduledPrivacy (kernel : Kernel) : ScheduledPrivacy d tls := by
  intro zs k n f g left right sim test le
  obtain ⟨authL,authR,bound⟩ := workspaceConfidentiality kernel
    (left.sampled kernel) (right.sampled kernel) sim test le
  refine ⟨authL,authR,bound,?_⟩
  intro same
  rw [matchedShapeCount same,Nat.add_zero] at bound
  exact bound

end JobChannel.HTTPS.Agent.Unified
