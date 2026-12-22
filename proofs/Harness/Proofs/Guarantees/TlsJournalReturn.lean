import Harness.Proofs.Guarantees.TlsJournalSpec

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot
open Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.HTTPS.Agent (KernelRun)
open JobChannel.HTTPS.Agent.ServiceElf.Transport (InLibrary CallbackSite)
open Kernel.Spec.Machine (stackTop)
open scoped JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {ed : JobChannel.Controller.Edition}
    {k i j l t : Nat} {f : SecureForeign}

theorem TlsResumed.other (ret : TlsResumed r i j)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (write : stackTop (slotCpu r (i+1)) ≠ pcAt ServiceSite.writeResume)
    (read : stackTop (slotCpu r (i+1)) ≠ pcAt ServiceSite.readResume) :
    JournalQuiet r (i+1) (j+1) := by
  intro u lo hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
  · exact ret.quiet u lo lt
  subst u
  have miss {off : Nat} (ne : stackTop (slotCpu r (i+1)) ≠ pcAt off) :
      serviceArrival r j off = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    exact ne (ret.back.1.symm.trans (arrival_iff.mp hit).2.2)
  refine ⟨miss ?_,miss ?_,miss write,miss read⟩
  · intro eq
    apply outer
    rw [eq]
    decide
  · intro eq
    apply outer
    rw [eq]
    decide

end Harness.Proofs.ServiceObservable
