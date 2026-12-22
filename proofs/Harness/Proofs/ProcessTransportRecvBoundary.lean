import Harness.Proofs.ProcessTransportCursorCall

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.PageTable Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {s : Slot.CPU} {z : Socket} {cfg : FilterConfig}

theorem Linked.backed (link : Linked r k n t cfg z s)
    (view : ViewAt r k t) : Slot.Backed s.external.ram := by
  have bound := link.bound
  have live := view.backed 0 (k+n) (by omega) (by omega) link.user
  intro x valid
  have h := link.agree.bytes x.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  have addr : (Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    Window.translates.mpr ⟨valid,rfl⟩
  have same := (mapped_read s.external addr).symm.trans h
  have ok := live _ (userByteAddress_in_slot (link.mapped _ valid))
  exact (congrArg Option.isSome same).trans ok

end JobChannel.HTTPS.Agent.ServiceElf.Transport
