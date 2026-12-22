import Harness.Proofs.ProcessTransportCursorCalls

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.PacketFilter
open Kernel.Spec.Machine (stackPtr stackTop)
open JobChannel.Controller (Edition)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu ServiceReadDelta ServiceFlag)
open X86 X86.Machine
open X86Proofs (ReadyToStep)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure InvocationFrame (r : KernelRun) (i j l : Nat) (f : SecureForeign)
    (s u : Slot.CPU) : Prop where
  changes : LibraryChanges f s u (stackPtr (slotCpu r (i+1))).toNat
  sampled : ServiceReadDelta (slotCpu r j) (slotCpu r l) (stackPtr (slotCpu r (i+1))).toNat
  flags : ∀ a, ServiceFlag a →
    PhysicalMemory.read (slotCpu r l).external a = PhysicalMemory.read (slotCpu r j).external a
  ready : ReadyToStep u
  back : mbedReturn (slotCpu r (i+1)) (slotCpu r l)
  result : mbedResult f (slotCpu r (i+1)) (slotCpu r l)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
