import Kernel.Proofs.NicAdminMacWriteBuffer
import Kernel.Proofs.DwordCompareWriteStage

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read DwordCompare.Write.BufferPost.good
stack_read DwordCompare.Write.BufferPost.fail
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep park_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {i : Fin 16} {s ptr ret : Addr} {x : View}
  {n : Nat} {path : Bool}

theorem stageP (hw : valid w) (Ci : C → i ≠ 0) (h : Input i s ret x)
    (start : StackCopy.SCert n x (Ready x (s+80) ret ptr (copySite path))) :
    (result x i ≠ 0 ∧ ∃ cost, HighCert.ATrackTP w C ParkKeep (fun _ => False)
      (HighCopy.PoolLog w) cost x (Faulted x s ret)) ∨
    (result x i = 0 ∧ ∃ cost, HighCert.ATrackTP w C ParkKeep (fun _ => False)
      (HighCopy.PoolLog w) cost x (Staged x i s ret ptr path)) := by
  obtain ⟨m,run⟩ := bufferP (C := C) hw Ci h start
  by_cases ok : result x i = 0
  · exact .inr ⟨ok,m+4,run.bind fun _ post => HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.BufferPost.good post h ok)
      park_kstack⟩
  exact .inl ⟨ok,m+8,run.bind fun _ post => HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.BufferPost.fail post h ok)
    park_kstack⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
