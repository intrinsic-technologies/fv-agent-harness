import Kernel.Proofs.FsRecoveryFork
import Kernel.Proofs.FsRunChannels
import Kernel.Proofs.SlotModelCounter
import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.UserMapRunLayout

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (CallFrame OutsideCall IssuedCall)
open Direct.Schedule (procTF_nat OutsideTF)
open Direct.LoaderBoundary (PidBound)
open Direct.UserMap (LayoutWords layoutArea)
open Direct.FsRecovery (Bounded)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k l n : Nat}
  {b a d : PlatformState} {p : Fin 16} {ip : Addr} {m r : Ram} {owners : FsRun.Owners}

theorem fork_call_globals (fr : CallFrame p m r) : Frame (Window 0x20d020 0x1f0) m r := by
  intro q h
  unfold Window at h
  have inp : inData q := by unfold inData; omega
  refine fr q ⟨?_,.inr (.inr (.inl inp))⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem fork_call_fields (fr : CallFrame p m r) :
    Frame (Window (0x20d210 + 912*p.val + 688) 224) m r := by
  intro q h
  unfold Window at h
  refine fr q ⟨?_,.inl (.inl (by omega))⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem fork_call_fx (fr : CallFrame p m r) (valid : FxState.ValidSlot m p) :
    FxState.ValidSlot r p := by
  apply valid.frame
  intro q h
  refine fr q ⟨?_,.inl (FxState.Save.region_workspace p h)⟩
  unfold FxState.Save.region Window at h
  rw [FxState.slot_nat] at h
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
