import Harness.Proofs.ProcessTransportHighSysQuietSpec
import Harness.Proofs.ProcessTransportCursorDispatch

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
open Kernel.Proofs.Direct
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet serviceUser_iff arrival_iff)
open _root_.Harness.Proofs.ProcessSlotTransport (guestSyscall)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k start j t l : Nat} {p : Code.Port} {s b : Slot.CPU} {bs : Bytes}

theorem Request.kernel (req : Request p s) (hor : Horizon r k t)
    (lt : j < t) (before : Boundary r j s) : (r.state (j+1)).cpu.CPL ≠ 3 := by
  change (traceWith r.env r.signals r.initial (j+1)).cpu.CPL ≠ 3
  by_cases event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .NMI_Event
  · obtain ⟨_,zero⟩ := ProcessBoundary.pendingNmi_kernel (bootPin r) (hor.cov.mono lt)
      before.user event before.clear.movss before.clear.singleStep
    rw [zero]
    decide
  obtain ⟨call,_⟩ := guestSyscall (bootPin r) (hor.cov.mono lt)
    before.user event before.clear.singleStep before.agree before.mapped (codeAt req.site p.pin)
  rw [call.2.2.1]
  decide

theorem Retries.quiet (retry : Retries r start j s) (hor : Horizon r k t)
    (req : Request p s) (bound : l ≤ t) (gap : Away r.state 0 j l) :
    JournalQuiet r start l := by
  intro i lo hi
  have absent (off : Nat) : serviceArrival r i off = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨src,dst,_⟩ := arrival_iff.mp hit
    have user : User r.state i 0 := serviceUser_iff.mp src
    have before : Boundary r i s := by
      rcases Nat.lt_trichotomy i j with earlier|rfl|later
      · exact (retry.prior i lo earlier user).1
      · exact retry.here
      · exact (gap i later hi user).elim
    exact req.kernel hor (by omega) before (serviceUser_iff.mp dst).1
  exact ⟨absent _,absent _,absent _,absent _⟩

theorem Stopped.quiet (st : Stopped r start t s) (hor : Horizon r k t)
    (req : Request p s) : JournalQuiet r start t := by
  obtain ⟨_,_,retry,gap⟩ := st
  exact retry.quiet hor req (Nat.le_refl t) gap

theorem Returned.quiet (back : Returned r k start t l p s b bs) (hor : Horizon r k t)
    (req : Request p s) : JournalQuiet r start l := by
  obtain ⟨_,retry,_,ret⟩ := back.issue
  exact retry.quiet hor req back.bound ret.next.away

theorem stoppedQuiet : StoppedQuiet := by
  intro r k start t p s st hor req
  exact st.quiet hor req

theorem returnedQuiet : ReturnedQuiet := by
  intro r k start t l p s b bs back hor req
  exact back.quiet hor req

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
