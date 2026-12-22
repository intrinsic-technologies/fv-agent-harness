import Kernel.Proofs.FsRecoverySysCloseWrites
import Kernel.Proofs.ScheduleRunVisitRecord

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe.Linked
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l : Nat} {a b c : PlatformState} {o : StepObs}

theorem NoAllocation.ofFile (fr : Frame Kernel.Proofs.Registry.fileBytes m n) : NoAllocation m n := by
  intro q h
  rw [used_count,count] at h ⊢
  have bounds := pipeField_toNat (i := q.val) (off := 0) (by omega)
  have inside : Inside Kernel.Proofs.Registry.fileBytes (pipeField q.val 0) (32/8) :=
    ⟨by omega,by omega,fun p lo hi => .inr ⟨by omega,by omega⟩⟩
  exact (fr.load inside).symm.trans h

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
