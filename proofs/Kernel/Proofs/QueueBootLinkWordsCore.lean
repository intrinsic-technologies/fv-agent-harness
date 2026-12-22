import Kernel.Proofs.NicBarLinkPass
import Kernel.Proofs.QueueBootTxSeat
import Kernel.Proofs.FlowCertQueueCommand

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem txIndices_stable (hw : valid w) {p : Addr} (hp : EgressRun.TxIndices p) :
    LinkPoll.stable w p := by
  unfold EgressRun.TxIndices Window at hp
  have inp : Inputs p := SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  have nic : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    unfold NicMemory
    rw [nic_addr hw]
    change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
    omega
  refine ⟨⟨Inputs.stable hw inp,?_,?_,?_,?_⟩,nic⟩ <;> (unfold Window; omega)

theorem LinkPoll.Pass.txSeat (hw : valid w) (p : LinkPoll.Pass w e sig b i x j y)
    (seat : TxSeat x) : TxSeat y :=
  seat.keep p.same (p.frame.mono fun _ hq => txIndices_stable hw hq)

end Kernel.Proofs.Direct.NicBar
