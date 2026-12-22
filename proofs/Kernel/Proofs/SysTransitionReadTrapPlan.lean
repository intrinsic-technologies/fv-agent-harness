import Kernel.Proofs.SysTransitionReadBodyPublic
import Kernel.Proofs.SysTransitionStrongPark

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {n j : Nat} {a base : PlatformState} {i : Fin 16} {s ret : Addr} {R : Resume.Post}

theorem slotStores_dma (p : Addr) (v : UInt8) (hp : UserCopy.Bulk.slotStores true i p v) :
    ¬ Direct.HighCert.Dma p := by
  have b := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds i).1
  have c := hp.2.1
  intro d
  have := d.2
  omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem slotStores_nic (hw : valid w) (p : Addr) (v : UInt8)
    (hp : UserCopy.Bulk.slotStores true i p v) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have b := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds i).1
  have c := hp.2.1
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem CodeCheck.dropReads {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
    {k : Nat} {b c : PlatformState} {o : StepObs}
    (h : CodeCheck D J w e sig (TameKcR C K e sig) k b c o) :
    CodeCheck D J w e sig (TameKc K e sig) k b c o :=
  ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
