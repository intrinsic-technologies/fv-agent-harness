import Harness.Proofs.ProcessSlotService
import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorStart

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure ColdMain (r : KernelRun) (k : Nat) (s u : Slot.CPU) : Prop where
  frame : Launch.Machine.Frame u 0x4991 6 [pcAt 0x13]
  sp : stackPtr u = 0x103feffb8
  argv : gpr u 6 = stackPtr s + 8
  argc : gpr u 7 = memLoad s.external (stackPtr s) 64
  delta : Binary.Change s u 0x103feffb8 0x103feffc0
  inputs : Launch.Machine.Inputs u (Slot.pageOf r k)
  loads : Slot.Loads u.external.ram
  live : Slot.Backed u.external.ram
  access : GlobalAccess u
  socket : SocketAt u {}

def ColdStart : Prop :=
  ∀ {r : KernelRun} {k t : Nat} {cfg : FilterConfig} {s : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t →
    Slot.ProcessLaunch.ServiceGuest r k s → Linked r k 0 t cfg {} s →
    WireFromTls r t ∨ ∃ n u, 0 < n ∧ Linked r k n t cfg {} u ∧
      NoSend r k (k+n) ∧ ColdMain r k s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport
