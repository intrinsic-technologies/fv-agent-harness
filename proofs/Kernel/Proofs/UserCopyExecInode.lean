import Kernel.Proofs.AssemblyExecLoaderResult
import Kernel.Proofs.UserCopyFsRule
import Kernel.Proofs.UserCopyNoEntryVmSteps
import Kernel.Proofs.UserCopyCallerRead

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem FTrackLU.tameChecked {callerSlot : Fin 16} {w : InitialWorld} {C : Prop}
    {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
    {n : Nat} {x : View} {Q : View → Prop} (h : FTrackLU w C D J K n x Q) :
    ATrackUS (CopyGuard.Entry callerSlot) w C K D J n x Q := by
  have off {y : View} {pc : Addr} (eq : y.pc = pc) (away : CopyGuard.Away pc) :
      StackCopy.CopySite (CopyGuard.Entry callerSlot) y := by
    rw [← eq] at away
    exact ⟨away.2.1,fun hit =>
      (away.2.2.2 ((hit.resolve_left away.1).resolve_left away.2.2.1)).elim⟩
  induction h with
  | done p => exact .done p
  | issue site skip away mx eq g st _ ih =>
    exact .issue site eq g st ⟨⟨tame_of_logged skip mx,.inl away.1⟩,off eq away⟩ ih
  | memory site pub _ slot svc skip away mx eq g log st _ ih =>
    exact .memory site pub slot svc eq g log st ⟨⟨tame_of_logged skip mx,.inl away.1⟩,off eq away⟩ ih

fs_handler [
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS => Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.tameS =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.tameChecked,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapPagePhys =>
    Kernel.Proofs.CopyVM.Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapPagePhys
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecLoadVisit.inodeResultS

end Kernel.Proofs.Direct.SlotModel.HighCert
