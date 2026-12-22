import Harness.Proofs.ProcessTransportCursorSplit
import Harness.Proofs.ProcessSlotEffect

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport (ExecClear WindowMapped Agree)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {t i j : Nat} {s u : Slot.CPU} {bs actual : List UInt8}

theorem SiteInput.bytes (h : SiteInput r t i j s u bs) (pin : Slice image i actual)
    (len : siteLength i = actual.length := by rfl) : bs = actual := by
  apply List.ext_getElem (h.size.symm.trans len)
  intro a lt hi
  exact (h.pin.2 ⟨a,lt⟩).symm.trans (pin.2 ⟨a,hi⟩)

theorem SiteOutput.ofAfter {known : Nat → Bool}
    (out : User r.state (j+1) 0 ∧ ExecClear (r.state (j+1)).cpu ∧
      (r.state (j+1)).cpu.CR3 = Kernel.Spec.Layout.c6iMetalLayout.slotPml4 0 ∧
      WindowMapped Slot.pages 0 (r.state (j+1)).cpu.external ∧ Agree 0 known u (r.state (j+1)))
    (le : ∀ bit, (liveOut i).getLsbD bit = true → known bit = true) : SiteOutput r i j u := by
  obtain ⟨user,clear,root,mapped,agree⟩ := out
  exact ⟨user,clear,root,mapped,agree.mono le⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
