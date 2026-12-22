import Harness.Proofs.ProcessTransportConnectIssue
import Harness.Proofs.ProcessTransportConnectSyscalls
import Harness.Proofs.ProcessTransportConnectRandom

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ServiceElf.Ops

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {k l n : Nat} {s a : Slot.CPU} {vs : List Word} {known : Nat → Bool}

theorem RandomRequest.span (h : RandomRequest s a n vs) :
    Window.Span Slot.pages (gpr a 7).toNat 6 := by
  have high : Window.Span Slot.pages (stackPtr a).toNat 8 :=
    h.frame.bank.used.1.mem.1
  have addr : gpr a 7 = bump (stackPtr a) 2 := h.buffer
  rw [addr,Window.advanced high (by decide)]
  exact Window.subspan high (by decide)

theorem RandomRequest.code (h : RandomRequest s a n vs) : CodeAt a [15,5] := by
  have hi := ServiceElf.slice_code h.frame.mapped pinned2c3
  intro i lt
  rw [offsetBy,h.frame.rip]
  exact (hi _ (mem_codeRange _ _ i lt)).2

end JobChannel.HTTPS.Agent.ServiceElf.Transport
