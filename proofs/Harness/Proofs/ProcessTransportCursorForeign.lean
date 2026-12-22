import Harness.Proofs.ProcessTransportCursorOpen
import Harness.Proofs.ProcessTransportCursorSession

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open JobChannel.Startup (pcAt)
open Kernel.Spec.PacketFilter Kernel.Spec.Guarantees Kernel.Spec.Execution
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff arrival_iff)
open Kernel.Spec.Machine (stackTop)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n m t : Nat} {s u : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {f : SecureForeign}

structure ForeignEdge (r : KernelRun) (k m t : Nat) (cfg : FilterConfig)
    (z : Socket) (s u : Slot.CPU) (f : SecureForeign) : Prop where
  before : Linked r k m t cfg z s
  after : Linked r k (m+1) t cfg z u
  entered : serviceArrival r (k+m) f.pc = true
  caller : ¬ mbedCode (r.state (k+m)).cpu.RIP
  code : mbedCode (r.state (k+m+1)).cpu.RIP

theorem Linked.foreignEdge (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (edge : ServiceStep s u) (target : u.RIP = pcAt f.pc)
    (caller : ¬ mbedCode s.RIP) (code : mbedCode u.RIP) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ ForeignEdge r k m t cfg z s u f := by
  rcases h.retry p (P := fun j => Boundary r (j+1) u)
      (fun j lo => p.advance view forms edge (by omega)) with done | ⟨m,le,lt,link,out⟩
  · exact .inl done
  have entered : serviceArrival r (k+m) f.pc = true :=
    arrival_iff.mpr ⟨serviceUser_iff.mpr link.user,serviceUser_iff.mpr out.user,
      out.agree.regs.rip.symm.trans target⟩
  have here : mbedCode (r.state (k+m+1)).cpu.RIP := out.agree.regs.rip ▸ code
  have away : ¬ mbedCode (r.state (k+m)).cpu.RIP := link.agree.regs.rip ▸ caller
  have quiet : Quiet r (k+m) := by
    constructor
    · apply Bool.eq_false_iff.mpr
      intro bad
      exact (by unfold mbedCode; decide : ¬ mbedCode (pcAt ServiceSite.connect)) (Eq.mp (congrArg mbedCode (arrival_iff.mp bad).2.2) here)
    · have miss : serviceArrival r (k+m) ServiceSite.sendBlock = false := by
        apply Bool.eq_false_iff.mpr
        intro bad
        exact (by unfold mbedCode; decide : ¬ mbedCode (pcAt ServiceSite.sendBlock)) (Eq.mp (congrArg mbedCode (arrival_iff.mp bad).2.2) here)
      rw [callbackEntry,miss,Bool.false_and]
  exact .inr ⟨m,le,link,⟨out,⟨link.toRecorded.quiet quiet,
    (sameAtUser p.frames lt link.user.1).trans link.frames⟩,lt⟩,entered,away,here⟩

theorem ForeignEdge.enter (edge : ForeignEdge r k m t cfg z s u f)
    (first : FirstUser r.state k) (key : Main.bootKey r k ≠ none)
    (args : mbedArguments f (slotCpu r (k+m+1)))
    (outer : ¬ CallbackSite (stackTop (slotCpu r (k+m+1)))) :
    InLibrary r k (k+m) (k+(m+1)) f := by
  apply InLibrary.enter first key (by omega) edge.entered edge.caller args edge.code
  intro eq
  apply outer
  rw [eq]
  decide

end JobChannel.HTTPS.Agent.ServiceElf.Transport
