import Harness.Proofs.WitnessSessionDriver
import Harness.Proofs.WitnessBoot
import Harness.Proofs.Controller.Built
import Harness.Proofs.IrqPipeClock

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness

open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Harness.Spec.Runtime
open Disclosure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def engine : Engine Unit AppInput where
  State := Unit
  init := id
  step := fun _ _ => ((),[])

def preResponse (r : KernelRun) (k n : Nat) (out : NicResult) : Session where
  run := r
  start := k
  steps := n
  outcome := out
  edition := Witness.bootTask
  trace := ⟨fun _ _ => False, fun _ => .tick .idle, fun _ => beginAt r k⟩

variable {r : KernelRun} {k n : Nat} {out : NicResult} {log : Pipes.Tape}

theorem authenticated (r : KernelRun) (k n : Nat) (out : NicResult) (server : ProviderLog) :
    Authenticated (preResponse r k n out).trace.receipts server :=
  fun _ _ impossible => False.elim impossible

def BeforeReply (log : Pipes.Tape) (n : Nat) :=
  ∀ i < n, ∀ bytes, (log i).event = .send .reply bytes → bytes = []

theorem BeforeReply.of_checked (h : Pipes.Checked r k log n)
    (empty : Pipes.sent r k n .reply = []) : BeforeReply log n := by
  rw [h.issued_eq] at empty
  clear h
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [Pipes.issued,List.append_eq_nil_iff] at empty
    intro i lt bytes send
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hi|rfl
    · exact ih empty.1 i hi bytes send
    have last := empty.2
    rw [send] at last
    exact last

theorem service_steps (h : BeforeReply log n) :
    ServiceSteps r k n Witness.bootTask (preResponse r k n out).trace log := by
  refine ⟨rfl,fun _ _ => .tick,?_⟩
  intro i hi bytes event
  rw [h _ hi _ event]
  exact List.nil_prefix

theorem inputs (kernel : Kernel) (x : Session) (log : Pipes.Tape) (q : Device.Report)
    (sel : q.Selected x.run x.clock) (cov : x.run.Covered x.clock) :
    Device.Inputs (driver x.run q) x.run x.start x.steps log (Privacy.pulses engine () x.tape) := by
  apply driver_inputs kernel
  · simpa only [Privacy.pulses,Engine.length,x.length] using sel
  · simpa only [Privacy.pulses,Engine.length,x.length] using cov

theorem before_reply_inputs (kernel : Kernel) (first : FirstUser r.state k)
    (uart : ∀ j, r.env.uartStatus j = 0x60) (unique : SingleReport r (k+n))
    (pre : BeforeReply log n) (cov : r.Covered (k+n)) (out : NicResult) (server : ProviderLog) :
    let x := preResponse r k n out
    ServiceSteps r k n Witness.bootTask x.trace log ∧ Authenticated x.trace.receipts server ∧
    ∃ q, Device.Inputs (driver r q) r k n log (Privacy.pulses engine () x.tape) := by
  obtain ⟨q,sel⟩ := report_of_first kernel first uart (Nat.le_add_right _ _) unique
  exact ⟨service_steps pre,authenticated _ _ _ _ _,q,inputs kernel (preResponse r k n out) log q sel cov⟩

theorem slot_first_request (kernel : Kernel) (sig : SignalSchedule) (k : Nat) :
    let r := boot kernel sig
    Controller.Slot2.Success Core.home r.world.elfController Witness.bootTask
      (Controller.owner Witness.bootTask) (Core.seed r k) :=
  Controller.Slot2.success Core.home _ (Controller.Built.file Witness.bootTask)

end JobChannel.HTTPS.Agent.Witness
