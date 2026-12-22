import Harness.Proofs.ProcessSlotLift

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch
open X86Proofs X86.UserProcess JobChannel.CoreTransfer
open Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport (Agree ExecClear WindowMapped)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure ServiceGuest (r : KernelRun) (k : Nat) (s : CPU) : Prop where
  agree : ∀ known, Agree 0 known s (r.state k)
  installed : Installed r k s
  loads : Loads s.external.ram
  sp : stackPtr s = 0x103feffc0

structure ServiceAtFirst (r : KernelRun) (k : Nat) : Prop where
  visit : FirstVisit r.state 0 k
  root : (r.state k).cpu.CR3 = c6iMetalLayout.slotPml4 0
  clear : ExecClear (r.state k).cpu
  mapped : WindowMapped pages 0 (r.state k).cpu.external
  physical : Begin r k
  guest : ∃ s, ServiceGuest r k s

def ServiceStartup : Prop :=
  ∀ {r : KernelRun} {k : Nat}, r.world.elfService = ServiceElf.image →
    FirstUser r.state k → ServiceAtFirst r k

end JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch
