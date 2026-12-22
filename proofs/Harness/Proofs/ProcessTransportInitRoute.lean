import Harness.Proofs.ProcessTransportInitObserved
import Harness.Proofs.ProcessTransportServiceJournal

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline (serviceArrival serviceUser)
open _root_.Harness.Spec.ServiceSecurity (SetupOp)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {start k n t i j f ra len : Nat} {cfg : FilterConfig}
  {z : Socket} {s u v a : Slot.CPU} {arg : Word} {op : SetupOp}

theorem Leg.quiet (h : Leg s u) : JournalTarget u.RIP := by
  rcases h.target with low | high
  · rw [low]; decide
  · refine ⟨?_,?_,?_,?_⟩ <;> intro eq <;> rw [eq] at high <;>
      revert high <;> decide

theorem Steps.route (path : Steps s u) : JournalRoute s u := by
  induction path with
  | one h => exact .one h.edge h.quiet
  | cons h _ ih => exact .cons h.edge h.quiet ih

def Arrival (start : Nat) (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket)
    (s u : Slot.CPU) (f ra : Nat) (arg : Word) : Prop :=
  (JournalQuiet r start t ∧ PostCalls r start t) ∨ ∃ m, n < m ∧
    JournalLinked start r k m t cfg z u ∧ Caller s u f ra arg ∧
    serviceArrival r (k+m-1) f = true

theorem Pointer.arrived (h : Pointer s a j arg) (c : Pushed a u f (pcAt ra))
    (edge : ServiceStep a u)
    (cut : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (link : JournalLinked start r k n t cfg z s)
    (callOk : JournalTarget (pcAt j) := by decide)
    (targetOk : JournalTarget (pcAt f) := by decide) :
    Arrival start r k n t cfg z s u f ra arg := by
  rcases link.serviceStep cut view forms h.edge (by rw [h.point.rip]; exact callOk) with
      done | ⟨b,lt,mid⟩
  · exact .inl done
  rcases mid.serviceStepLast cut view forms edge (by rw [c.rip]; exact targetOk) with
      done | ⟨m,more,last,entered,_⟩
  · exact .inl done
  exact .inr ⟨m,Nat.lt_trans lt more,last,h.call c,entered f c.rip⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
