import Harness.Proofs.ProcessCoreEndpoint
import Harness.Proofs.ProcessCoreExecute

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Gate JobChannel.CoreTransfer
open _root_.JobChannel.Harness (Pipe)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {r : KernelRun} {k n i j : Nat} {ed : Edition}

def InitialSend (r : KernelRun) (k n : Nat) (ed : Edition) : Prop :=
  Silent r k 0 n ∨ ∃ i p q, Silent r k 0 i ∧ Position r k n i q ∧
    Sending (Built.image ed) ed (Controller.owner ed) p q (Harness.prior []) (Dispatch.initialLeft (Controller.owner ed))
      (Dispatch.transcript (Controller.owner ed) [])

def TransferVisits (r : KernelRun) (k n : Nat) (ed : Edition) : Prop :=
  ∀ {i off ret : Nat} {caller a : CPU} {d : Pipe} {x : BitVec 64} {data : Bytes},
    Position r k n i a →
    Invocation (Built.image ed) caller a off ret [] d x data →
    Window.Span Slot2.pages x.toNat data.length →
    (d.writes = false → Virtual.Separate a x data.length) →
    Compiled.incoming (pcAt ret) = 0 →
    Core.Unobserved (Pipes.processTape r k) i n ∨
      ∃ j z back payload, i < j ∧ j ≤ n ∧
        (∀ left : List Signal, (back = false → left = []) → ∃ used : List Signal,
          Core.Visit (Pipes.processTape r k) a d i a (used ++ left) j z left back payload) ∧
        (j = n ∨ (back = true ∧ Position r k n j z))

def DispatchWalk (r : KernelRun) (k n : Nat) (ed : Edition) : Prop :=
  ∀ {i : Nat} {p q : CPU}, Silent r k 0 i → Position r k n i q →
    Sending (Built.image ed) ed (Controller.owner ed) p q (Harness.prior []) (Dispatch.initialLeft (Controller.owner ed))
      (Dispatch.transcript (Controller.owner ed) []) →
    ∃ signals, Core.Walk (Pipes.processTape r k) n i q signals

variable {log : Pipes.Tape} {d : Pipe} {b : Bytes} {l : Nat}

theorem earlier_visit {a s z : CPU} {rs left : List Signal} {back : Bool}
    (idle : Core.Unobserved log i j) (run : Core.Visit log a d j s rs l z left back b) :
    Core.Visit log a d i s rs l z left back b := by
  induction run with
  | cpu user pc step _ ih => exact .cpu user pc step (ih idle)
  | ret pc quiet => exact .ret pc (blank_join idle quiet)
  | wait pc quiet => exact .wait pc (blank_join idle quiet)
  | park pc quiet more => exact .park pc (blank_join idle quiet) more
  | reply pc kernel commit more => exact .reply pc kernel (contact_prepend idle commit) more

theorem earlier_walk {s : CPU} {rs : List Signal}
    (idle : Core.Unobserved log i j) (run : Core.Walk log n j s rs) :
    Core.Walk log n i s rs := by
  cases run with
  | done rest => exact .done (blank_join idle rest)
  | step go pc fd visit more last => exact .step go pc fd (earlier_visit idle visit) more last

theorem emits (trace : Scheduled r k n) (start : InitialSend r k n ed)
    (dispatch : DispatchWalk r k n ed) : Core.Emits r k n (Controller.owner ed) := by
  rcases start with idle | ⟨i,p,q,idle,z,send⟩
  · exact emits_before_calls trace.kernel trace.first trace.covered trace.view
      (fun j => idle.2 j (Nat.zero_le _))
  obtain ⟨signals,walk⟩ := dispatch idle z send
  exact emits_of_walk (trace.view.checked trace.kernel trace.first) send
    (earlier_walk (idle.unobserved trace (.inl rfl) z.hi) walk)

end JobChannel.HTTPS.Agent.ProcessCore
