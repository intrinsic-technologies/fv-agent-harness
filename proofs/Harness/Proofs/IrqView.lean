import Harness.Proofs.FamilyChoice
import Harness.Proofs.CopyFlow

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

noncomputable section

namespace JobChannel.HTTPS.Agent.Low.Irq

open X86 X86.Machine Kernel.Spec Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Harness.Spec.Runtime X86Proofs
open JobChannel.HTTPS.Agent.Device
open JobChannel.HTTPS.Agent.Low

structure View where
  real : JobChannel.HTTPS.Agent.KernelRun
  cut : Nat → Nat
  hit : Nat → Nat
  state : Nat → PlatformState
  Covered : Nat → Prop
  cfg : ∀ k, (state k).nic.cfg = Boot.card real.world.deviceMac
  code : ConfinementGuarantee large deploymentDestination →
    ∀ k, Covered k → Image (state k).cpu.external
  step : ∀ k (t : X86.State Ram),
    (processor real.env (state k)).1 = some (.next t) →
    (state (k+1)).cpu = {t with
      external := (state (k+1)).cpu.external
      oracle := (state (k+1)).cpu.oracle
      traceEventsRev := (state (k+1)).cpu.traceEventsRev
      Next_IP := (state (k+1)).cpu.Next_IP} ∧
    (∀ x, ¬(Boot.card real.world.deviceMac).writable x →
      (state (k+1)).cpu.external[x]? = t.external[x]?) ∧
    (Covered k → Covered (k+1))

abbrev View.world (v : View) := v.real.world
abbrev View.env (v : View) := v.real.env
abbrev View.obs (v : View) (k : Nat) := v.real.obs (v.hit k)

abbrev KernelRun [_deployment : Harness.Spec.Deployment] := View
abbrev Run (_ : KernelArtifact) := View
abbrev Run.state {a : KernelArtifact} (v : Run a) := View.state v
abbrev Run.Covered {a : KernelArtifact} (v : Run a) := View.Covered v
abbrev Run.env {a : KernelArtifact} (v : Run a) := View.env v
abbrev Run.world {a : KernelArtifact} (v : Run a) := View.world v
abbrev Run.initial {a : KernelArtifact} (v : Run a) := v.real.initial
abbrev Run.boot {a : KernelArtifact} (v : Run a) := v.real.boot

namespace Device

variable {σ : Type} {r : View} {n : Nat} {x : Word} {m : Monitor σ}

def before [_deployment : Harness.Spec.Deployment] (r : View) (k : Nat) := r.state k

theorem raised_ram (r : View) (n : Nat) :
    (before r n).cpu.external = (r.state n).cpu.external := rfl

theorem actual (_kernel : Kernel) (r : View) (n : Nat) :
    ∃ b, Attached (r.state n) b ∧ b.cfg = Boot.card r.world.deviceMac := by
  let s := r.state n
  exact ⟨⟨s.nic.cfg,s.nic.dev,s.stepNum,s.rxCursor,Nic.mask s.nic.cfg s.cpu.external⟩,
    ⟨rfl,rfl,rfl,rfl⟩,r.cfg n⟩

theorem outside (_kernel : Kernel) (_cov : r.Covered n) {v : X86.State Ram}
    (cpu : (processor r.env (before r n)).1 = some (.next v))
    (off : ¬(Boot.card r.world.deviceMac).writable x) :
    (r.state (n+1)).cpu.external[x]? = v.external[x]? := (r.step n v cpu).2.1 _ off

def serial [_deployment : Harness.Spec.Deployment] (r : View) (n : Nat) := (List.range n).flatMap fun k => (r.obs k).uartWrites

structure Synced [_deployment : Harness.Spec.Deployment] {σ : Type} (m : Monitor σ) (r : View) (n : Nat) : Prop where
  device : Attached (r.state n) m.bus
  used : m.used = (serial r n).length

def Issues [_deployment : Harness.Spec.Deployment] (r : View) (n : Nat) (s : Bus) (xs : Stores) : Prop :=
  ∀ m, memory r.env (before r n) = some m →
    Nic.Agree s.cfg (applyStores s.ram xs) m

structure Driven [_deployment : Harness.Spec.Deployment] {σ : Type} (a : Action σ) (b : Bus) (r : View) (n : Nat) : Prop where
  environment : a.input = environment r.env b.index
  cpu : Issues r n b a.writes
  count : a.count = prints r.env (before r n)

theorem quiet {a : Action σ} (sync : Synced m r n)
    (env : a.input = environment r.env m.bus.index)
    (cpu : ∀ mem, memory r.env (before r n) = some mem →
      Nic.Agree m.bus.cfg (r.state n).cpu.external mem)
    (empty : a.writes = []) (count : a.count = prints r.env (before r n)) :
    Driven a m.bus r n := by
  refine ⟨env,?_,count⟩
  intro u h x hit
  rw [empty,← sync.device.ram]
  exact (Nic.mask_agree _ _ x hit).trans (cpu u h x hit)

end Device

namespace Low

structure Ordinary (_r : View) : Prop where
  booted : Kernel

def stage (r : View) (k : Nat) : Cpu :=
  let b := Irq.Device.before r k
  { b.cpu with external := { ram := b.cpu.external, status := r.env.uartStatus b.stepNum } }

abbrev binding (r : View) (k : Nat) : Bindings :=
  mkStepBindings r.env.staticBindings (Irq.Device.before r k).tsc

abbrev Reached (r : View) (k : Nat) (root p : Word) :=
  @At (binding r k) root (stage r k) p (r.Covered k)

theorem image (proof : ConfinementGuarantee large deploymentDestination)
    (r : View) (k : Nat) (covered : r.Covered k) :
    Image (r.state k).cpu.external := r.code proof k covered

def quietResult (r : View) (k : Nat) (t : Cpu) :=
  processor r.env (Irq.Device.before r k) = (some (.next (raw t)),[])

variable {s t : Cpu} {root p : Word} {r : View} {k : Nat}

theorem quietResult.next (h : quietResult r k t) (_o : Ordinary r) :
    stage r (k+1) = {t with
      external := (stage r (k+1)).external
      oracle := (stage r (k+1)).oracle
      traceEventsRev := (stage r (k+1)).traceEventsRev
      Next_IP := (stage r (k+1)).Next_IP} := by
  have eq := (r.step k (raw t) (congrArg Prod.fst h)).1
  unfold stage Irq.Device.before
  dsimp only
  rw [eq]
  rfl

theorem Trap.advanceCoverage (res : quietResult r k t) (covered : r.Covered k) :
    r.Covered (k+1) := (r.step k (raw t) (congrArg Prod.fst res)).2.2 covered

theorem Active.rebind {j : Nat} (h : @Active (binding r k) root s) :
    @Active (binding r j) root s := by
  letI := binding r k
  exact @Active.mk (binding r j) root s h.cpu h.running
    (@DecoderFeatures.mk (binding r j) _ _ h.decoder.lzcnt h.decoder.mmx h.decoder.sse
      h.decoder.sse2 h.decoder.cetSS h.decoder.cmpxchg16b) h.kernel h.rpl h.csCode h.csData
    h.stack h.ssCode h.ssData h.dsCode h.dsData h.cr3eq h.kernelRoot h.aligned h.rootBound
    h.cr0 h.cr4 h.pks h.maxPA h.smrr h.memoryType h.lam h.lass h.lamSup h.lassOff h.tables

theorem quietResult.ready (h : quietResult r k t) (o : Ordinary r) (_cov : r.Covered k)
    (ok : @Active (binding r k) root t) : @Active (binding r (k+1)) root (stage r (k+1)) := by
  letI := binding r k
  apply Active.rebind (k := k)
  apply ok.of_fixedPart
  · rw [h.next o]
    rfl
  · apply ok.tables.of_agree
    intro x hx
    exact (r.step k (raw t) (congrArg Prod.fst h)).2.1 x (awayTable r.real x hx)

theorem quietResult.atNext (h : quietResult r k t) (o : Ordinary r)
    (ok : @Active (binding r k) root t) (dest : t.RIP = p) (covered : r.Covered k) :
    Reached r (k+1) root p := by
  letI := binding r (k+1)
  have more := Trap.advanceCoverage h covered
  constructor
  · exact h.ready o covered ok
  · rw [h.next o]; exact dest
  · exact image o.booted.confinement r _ more
  · exact more

structure NoIssue [_deployment : Harness.Spec.Deployment] (r : View) (k : Nat) : Prop where
  driven : ∀ {σ : Type} {m : Monitor σ} {action : Action σ}, Irq.Device.Synced m r k →
    action.input = environment r.env m.bus.index → action.writes = [] →
    action.count = 0 → Irq.Device.Driven action m.bus r k

end Low
end JobChannel.HTTPS.Agent.Low.Irq
