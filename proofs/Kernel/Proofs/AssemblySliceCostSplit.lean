import Kernel.Proofs.AssemblySliceCostPeer
import Kernel.Proofs.AssemblySliceCostInvalid
import Kernel.Proofs.FlowCertAssemblyPeerStatus

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Schedule (Logged ChangeDetail)
open SlotModel.Schedule (PeerChanged)
open SlotModel.SysTransition (CanResume BadStart procWord slotNum current_load badExitCost failedChecks)
open KeyHandoff (GuardCheck)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k n l : Nat} {u v : Fin 16} {ret addr : Addr}

theorem restoredSlot (ch : PeerChanged w e sig u v ret addr l x y) :
    ramReadU32 y.cpu.external ProcessRun.lm.currentSlotAddr = v.val.toUInt32 := by
  apply UInt32.toBitVec_inj.mp
  rw [← current_load]
  exact ch.atRestore.active.trans ((by decide +kernel : ∀ i : Fin 16,
    (slotNum i).setWidth 32 = i.val.toUInt32.toBitVec) v)

omit [Kernel.Proofs.NetworkConfig] in
theorem PeerReply.rejectCost {m : Ram} (r : PeerReply m v) :
    badExitCost v m = 150 := by
  simp only [badExitCost,failedChecks,r.selectors.1,r.selectors.2,↓reduceIte]

def replyCost (v : Fin 16) (m : Ram) : Nat :=
  if (procWord v m 17).toNat < 2^47 then 153 else 150

end Kernel.Proofs.Direct.Assembly.Slice
