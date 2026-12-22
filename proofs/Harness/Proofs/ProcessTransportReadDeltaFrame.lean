import Harness.Proofs.ProcessTransportReadDeltaSpec
import Harness.Proofs.ProcessTransportCursorChanges
import Harness.Proofs.ProcessTransportCursorReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine (stackPtr)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open X86Proofs (ReadyToStep)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j l : Nat} {f : SecureForeign} {s u : Slot.CPU}

theorem InvocationFrame.ofChanges (entry : Boundary r j s) (leave : Boundary r l u)
    (changes : LibraryChanges f s u (stackPtr (slotCpu r (i+1))).toNat)
    (ready : ReadyToStep u) (back : mbedReturn (slotCpu r (i+1)) (slotCpu r l))
    (result : mbedResult f (slotCpu r (i+1)) (slotCpu r l)) :
    InvocationFrame r i j l f s u := by
  have full : LibraryChanges f (slotCpu r j) (slotCpu r l) (stackPtr (slotCpu r (i+1))).toNat :=
    (LibraryChanges.sameVisit entry.lifted entry).join
      (changes.join (.sameVisit leave leave.lifted))
  have delta := full.read
  exact ⟨changes,⟨⟨fun ok => delta.change.rights (ty := .Memory_Read) ok,delta.change.other⟩,
    delta.keep⟩,full.flags,ready,back,result⟩

theorem InvocationFrame.returned (h : InvocationFrame r i (i+1) l f s u)
    (entry : Boundary r (i+1) s) (leave : Boundary r l u) : LibraryReturn f s u := by
  have changes := h.changes
  have sp : stackPtr (slotCpu r (i+1)) = stackPtr s := entry.projection.sp
  rw [sp] at changes
  obtain ⟨back,result⟩ := entry.returned leave h.back h.result
  exact ⟨changes,h.ready,back,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
