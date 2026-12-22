import Kernel.Proofs.ServiceNoFileFrame
import Kernel.Proofs.ColdGuardSlotFcntlAlias

namespace Kernel.Proofs.Direct.ServiceNoFile
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView
open SlotModel.FsRun.Fcntl (Action Updates)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Safe.fcntl {x : View} {p : Slot} {ret : Addr} {r : Ram} {a : Action}
    (h : Safe x.ram) (upd : Updates x p ret r a)
    (kind : ∀ o : Files.Description, ramReadU32 r (Transport.openFileAddr link o.val + 4) =
      ramReadU32 x.ram (Transport.openFileAddr link o.val + 4)) : Safe r := by
  intro q small other d o idx
  obtain ⟨f,copy⟩ := upd.aliasOf q d
  have prior : FsRun.number r q d = FsRun.number x.ram q f :=
    congrArg UInt16.toNat copy.number
  have old := h q small other f o (prior.symm.trans idx)
  unfold FsRun.fileKind at old ⊢
  rw [Nat.add_sub_cancel,kind o]
  rw [Nat.add_sub_cancel] at old
  exact old

end Kernel.Proofs.Direct.ServiceNoFile
