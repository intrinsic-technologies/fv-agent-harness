import Harness.Proofs.ProcessScrubSuspended

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.ServiceSlot
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport (Boundary)
open Kernel.Spec.Machine Kernel.Spec.PageTable Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView (nr)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] Harness.Spec.Runtime.Run.state

theorem Destinations.readMapped {r : KernelRun} {i : Nat} {s : SlotCPU}
    (dst : Destinations s) (pre : Boundary r i s) (read : nr r.state i = 0) :
    ∀ d, d < min (regRdx (r.state i).cpu).toNat 4096 →
      ∃ p, userByteAddress (r.state i).cpu.external 0
        ((regRsi (r.state i).cpu).toNat + d) true p := by
  have rax : gpr s 0 = (r.state i).cpu.GPR[0] := pre.agree.regs.gpr ⟨0,by decide⟩
  have rsi : gpr s 6 = regRsi (r.state i).cpu := pre.agree.regs.gpr ⟨6,by decide⟩
  have rdx : gpr s 2 = regRdx (r.state i).cpu := pre.agree.regs.gpr ⟨2,by decide⟩
  have zero : gpr s 0 = 0 := by
    apply BitVec.eq_of_toNat_eq
    exact (congrArg BitVec.toNat rax).trans read
  have span := (dst.1 zero).1
  rw [rsi,rdx] at span
  intro d lt
  have live := span d (Nat.lt_of_lt_of_le lt (Nat.min_le_left _ _))
  exact ⟨_,pre.mapped _ live⟩

end Harness.Proofs.ProcessScrub
