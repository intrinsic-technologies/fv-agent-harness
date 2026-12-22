import Kernel.Proofs.AssemblyStrongKernel
import Kernel.Proofs.RoleLoaderExecInodeAnnot
import Kernel.Proofs.FamilyVmMapLoggedPlan
import Kernel.Proofs.UserCopyRunLowPolicy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (ReadsAt ParkKeep StoresAvoid park_before costCarry)
open SlotModel.NanoTime.Sys (WithControl)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n t : Nat} {a d : PlatformState} {o : StepObs} {i : Fin 16} {R : Resume.Post}

abbrev SlotTame (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  WithControl (SlotModel.HighCert.KernelCode.Checked (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig
    (SlotModel.HighCert.TameCheck (i ≠ 0) SlotModel.HighCert.keptMac w e sig))

theorem SlotTame.park (chk : SlotTame i w e sig t a d o) : StoresAvoid ParkKeep e sig t a := by
  intro q v mem hq
  have avoid := chk.1.2.1.2
  rcases hq with ⟨j,rfl⟩ | mac | flag | role | ⟨r,pipe⟩
  · have hj := SlotModel.SysTransition.filter_nat j
    have hJ := chk.1.1.trace.journal mem (fun hw' => by have := hw'.bounds; omega)
      (by rw [InterruptFrame.inside]; omega)
    have := Nat.le_trans (c6iMetalLayout_slotBounds i).1 hJ.2.1
    omega
  · exact avoid q v mem (.inr (.inl mac))
  · exact avoid q v mem (.inr (.inr flag))
  · exact avoid q v mem (.inl (.inl role))
  · have := SlotModel.SysTransition.pipe_nat r
    unfold Direct.BootRow Direct.Window at pipe
    exact avoid q v mem (.inl (.inr (.inr ⟨by omega,by omega⟩)))

theorem SlotTame.reads (chk : SlotTame i w e sig t a d o)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i) : ReadsAt e sig t a := by
  by_cases hs : i = 0
  · intro v act ne
    exfalso
    apply ne
    have zero : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig t) a).cpu.CR3 = some 0 := by
      rw [(raised_fields (sig t) a).2.2.2.2.2.2.2.1,root,hs]
      exact Direct.Schedule.active_slot 0
    exact (Option.some.inj (act.symm.trans zero))
  · exact chk.1.2.1.1.2 hs

theorem SlotTame.strong (hit : SlotTame i w e sig t a d o)
    (model : BootPair.ModelReplay w e sig t a) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (b : PlatformState) : StrongTick w e sig b t a d o :=
  StrongTick.secure ⟨hit.1.1,hit.1.2.1.1.1⟩ hit.2 model (hit.reads root)
    (park_before hit.park hit.1.1.replays) (fun _ _ no _ => no.elim)

end Kernel.Proofs.Direct.Assembly.Slice
