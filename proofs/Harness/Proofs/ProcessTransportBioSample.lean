import Harness.Proofs.ProcessTransportBioComplete
import Harness.Proofs.ProcessTransportBioGuest

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (slotCpu ServiceDelta ServiceFlag ServiceReadDelta)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j top depth : Nat} {s u : Slot.CPU}
    {cfg : FilterConfig} {z z' : Socket} {bs rest : Bytes}
    {env : Secure.Environment Slot.Mem}

theorem sameVisit (a : Boundary r i s) (b : Boundary r i u) : SendWrites s u top depth :=
  ⟨⟨⟨(a.change b).rights,fun x _ => a.sameRead b x⟩,
    fun x _ _ => a.sameRead b x⟩,fun x _ => a.sameRead b x⟩

theorem Completed.sampled (h : Completed env s u cfg z z' bs rest)
    (entry : Boundary r i s) (leave : Boundary r j u) :
    mbedReturn (slotCpu r i) (slotCpu r j) ∧
    _root_.Harness.Spec.ServiceSecurity.Kept (slotCpu r i) (slotCpu r j) ∧
    SendWrites (slotCpu r i) (slotCpu r j) (stackPtr (slotCpu r i)).toNat 376 := by
  have sp : stackPtr (slotCpu r i) = stackPtr s := entry.projection.sp
  refine ⟨⟨leave.rip.trans (h.out.rip.trans entry.projection.top.symm),
    leave.projection.sp.trans (h.out.rsp.trans (congrArg (· + 8) sp.symm))⟩,?_,?_⟩
  · intro g ok
    have small : ∀ g ∈ preserved, g < 16 := by decide
    exact (leave.gpr g (small g ok)).trans
      ((h.out.saved g ok).trans (entry.gpr g (small g ok)).symm)
  · rw [sp]
    exact ((sameVisit entry.lifted entry).join h.writes).join (sameVisit leave leave.lifted)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
