import Harness.Proofs.ProcessTransportCursorChanges
import Harness.Proofs.ProcessTransportCursorPending
import Harness.Proofs.ProcessTransportConnectCopyOut

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
open JobChannel.Startup JobChannel.Gate JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess
open X86Proofs hiding stackPtr
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open Kernel.Spec.Machine (stackPtr)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {i j k l t top : Nat} {f : SecureForeign}

theorem sampleBacked (view : ViewAt r k t) (lo : k ≤ j) (hi : j ≤ t)
    (user : User r.state j 0) : Slot.Backed (slotCpu r j).external.ram := by
  intro x valid
  change (PhysicalMemory.read (r.state j).cpu.external (Slot.phys x)).isSome
  rw [Slot.ProcessLaunch.phys_eq]
  exact view.backed 0 j lo (by omega) user _ (serviceByteInside valid 0)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
