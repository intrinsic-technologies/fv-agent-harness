import Harness.Proofs.ProcessToolsOrdinary
import Kernel.Proofs.ProcessFetchReady
import Kernel.Proofs.ProcessPendingNmi

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView (User Next Call)
open Kernel.Proofs.Direct (pin)
open Kernel.Proofs.Direct.ProcessBoundary
open Harness.Proofs.ProcessSlotTransport
open Harness.Spec.Runtime

variable {r : KernelRun} {k n : Nat} {p : Fin 16} {forms : Forms}

theorem follows (equal : pin = large) (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (sim : SlotTransportFor forms) (sites : SiteForms forms) : Follows r k n p := by
  have hb : Booted pin r.world r.env r.initial := by rw [equal]; exact r.boot
  intro j lo hi s t h step
  have now := cov.mono (show j+1 ≤ k+n from hi)
  by_cases event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .NMI_Event
  · obtain ⟨del,priv⟩ := pendingNmi_kernel hb now h.user event h.clear.movss h.clear.singleStep
    refine ⟨no_call_nmi kernel now del,?_⟩
    intro l bound next
    obtain ⟨sample,clear,_⟩ := h.toSample.stutter equal kernel cov pv lo bound next h.clear del priv
    exact .inl ⟨sample,clear⟩
  have src := steppedReady hb (cov.mono (Nat.le_of_lt hi)) h.user
  have quiet : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .No_Event ∨
      (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .Interrupt_Event := by
    rcases src.event with no | irq | nmi
    · exact .inl no
    · exact .inr irq
    · exact (event nmi).elim
  obtain ⟨sample,clear,miss⟩ :=
    h.toSample.advance sim sites now (pv.user p j lo hi h.user) quiet src.masked h.clear step
  refine ⟨miss,?_⟩
  intro l bound next
  rw [sample.nextTime next]
  exact .inr ⟨sample,clear⟩

end JobChannel.HTTPS.Agent.ProcessTools
