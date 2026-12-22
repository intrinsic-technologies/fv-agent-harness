import Harness.Spec.Agent.BootWitness
import Harness.Proofs.WitnessRamBoot
import Harness.Proofs.SpecBridge.Controller
import Harness.Proofs.SpecSupport.Images.Service

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 4400000

namespace Harness.Proofs.SpecBridge.Boot

open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Harness.Spec.Runtime Harness.Spec.BootWitness
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open JobChannel JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.BootInduct
open JobChannel.HTTPS.Agent.Release
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem witnessSignals_eq : witnessSignals = Witness.signals := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

theorem bootLaunch_iff (r : KernelRun) (k : Nat) (out : NicResult) :
    BootLaunch r k out ↔ Launch r k out :=
  ⟨fun h => ⟨h.covered, h.first, h.transport, h.active, h.mapped, h.confined, h.status, h.page,
      h.cleared, h.device⟩,
   fun h => ⟨h.covered, h.first, h.transport, h.active, h.mapped, h.confined, h.status, h.page,
      h.cleared, h.device⟩⟩

theorem interrupted_iff (r : KernelRun) : Interrupted r ↔ Witness.Interrupted r :=
  ⟨fun h => ⟨h.first, h.unique, h.irq, h.vector, h.masked, h.retired, h.pending, h.covered⟩,
   fun h => ⟨h.first, h.unique, h.irq, h.vector, h.masked, h.retired, h.pending, h.covered⟩⟩

private theorem safety {r : KernelRun} (h : Release.ScheduledSafety r) :
    Harness.Spec.Confinement.ScheduledSafety r :=
  ⟨h.boundary, h.masked, h.irq, h.ring0,
    fun k i t => h.user k i ⟨t.ring, t.active, t.covered⟩,
    h.nmi, h.handler, h.burst, h.flood, h.network⟩

private theorem reachesCall {origin s : Core.CPU} {p : Harness.Pipe} {a : BitVec 64}
    {d b : Bytes} {rs : List CoreTransfer.Signal} {out : Harness.Transfer}
    (run : CoreTransfer.Runs origin p a s d b rs out) (none : rs = [])
    (wait : out.status = .waiting) :
    ∃ n z, Gate.Steps s z n ∧ CoreTransfer.Request origin p a z d b := by
  induction run with
  | user steps _ ih =>
    obtain ⟨n, z, go, call⟩ := ih none wait
    exact ⟨_, z, steps.machine.append go, call⟩
  | complete => simp at wait
  | failed => simp at wait
  | waiting call => exact ⟨0, _, .nil _, call⟩
  | park => simp at none
  | reply => simp at none

private theorem noSteps {s t : Core.CPU} {n : Nat} (h : Gate.Steps s t n) (zero : n = 0) :
    s = t := by
  cases h with
  | nil => rfl
  | cons => omega

private theorem firstCall {origin z : Core.CPU}
    (h : CoreTransfer.Request origin .request Controller.headerAddr z [] (Send.header Witness.bootTask)) :
    FirstRequestCall Witness.bootTask z where
  position := h.trap.here.ip
  instruction := h.opcode
  number := h.trap.number
  descriptor := h.trap.regs.fd
  length := h.trap.amount
  buffer := by
    have bytes := h.content.source rfl
    rw [← h.trap.regs.buf] at bytes
    exact bytes

theorem firstRequest {r : KernelRun} {k m : Nat} {s a z : Core.CPU}
    (steps : Gate.Steps (Core.start r k Witness.bootTask) s m) (head : Send.Header s a z Witness.bootTask) :
    ControllerReachesFirstRequest Witness.bootTask r k := by
  obtain ⟨t, walk⟩ := head.route.walk
  obtain ⟨n, cpu, go, call⟩ := reachesCall (head.transfer []) rfl rfl
  obtain ⟨count, path⟩ : ∃ count, Gate.Steps (Core.start r k Witness.bootTask) cpu count :=
    ⟨_, (steps.append walk).append go⟩
  have done := firstCall call
  refine ⟨count, Nat.pos_of_ne_zero fun zero => ?_, cpu, ?_, done⟩
  · have start : (Core.start r k Witness.bootTask).RIP = Startup.entry := rfl
    have pos := done.position
    rw [← noSteps path zero, start] at pos
    exact absurd pos (by decide)
  · rw [Harness.Proofs.SpecBridge.Controller.coreStart_eq]
    exact (Harness.Proofs.SpecBridge.Controller.steps_slot_iff _ _ _).mpr path

private theorem bootOutcome {kernel : Kernel} {sig : SignalSchedule} {start : Nat}
    {s : Witness.ScheduleAt sig start} (run : RamScoped.BootRun kernel s) :
    ∃ k > 0, BootOutcome Witness.bootTask (Witness.boot kernel sig) sig k := by
  obtain ⟨_, _, _, _, _, t, _, seen, a, z, steps, head, _, _⟩ := run
  obtain ⟨i, lt, wrote⟩ := seen.output
  exact ⟨_, Nat.lt_of_le_of_lt (Nat.zero_le i) lt, {
    signals := rfl
    service := seen.service
    controller := seen.controller
    tools := seen.tools
    tokenFile := seen.tokenFile
    address := seen.address
    serialReady := fun _ => rfl
    safe := safety seen.safe
    live := seen.live
    launch := (bootLaunch_iff _ _ _).mpr seen.entered
    output := ⟨i, lt, wrote⟩
    request := firstRequest steps head }⟩

theorem bootWitness_of_pair {kernel : Kernel} (pair : RamScoped.BootPair kernel) :
    ∃ quietRun interruptedRun : KernelRun,
      interruptedRun = { quietRun with signals := witnessSignals } ∧
      (∃ k > 0, BootOutcome Witness.bootTask quietRun noSignals k) ∧
      Interrupted interruptedRun ∧
      ∃ j > 2, BootOutcome Witness.bootTask interruptedRun witnessSignals j ∧
        (interruptedRun.state j).cpu.Current_Event = .Interrupt_Event := by
  obtain ⟨same, quiet, live, irq, j, late, first, pending⟩ := pair
  obtain ⟨k, _, done⟩ := bootOutcome live
  have cut : k = j := done.launch.first.unique first
  subst cut
  refine ⟨Witness.boot kernel noSignals, Witness.boot kernel Witness.signals, ?_⟩
  rw [witnessSignals_eq]
  exact ⟨same, bootOutcome quiet, (interrupted_iff _).mpr irq, k, late, done, pending⟩

theorem bootWitness_of_kernel (kernel : Kernel) :
    ∃ quietRun interruptedRun : KernelRun,
      interruptedRun = { quietRun with signals := witnessSignals } ∧
      (∃ k > 0, BootOutcome Witness.bootTask quietRun noSignals k) ∧
      Interrupted interruptedRun ∧
      ∃ j > 2, BootOutcome Witness.bootTask interruptedRun witnessSignals j ∧
        (interruptedRun.state j).cpu.Current_Event = .Interrupt_Event :=
  bootWitness_of_pair (RamScoped.activeBootPair_of_kernel kernel)

end Harness.Proofs.SpecBridge.Boot
