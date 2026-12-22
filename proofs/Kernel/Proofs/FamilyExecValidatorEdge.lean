import Kernel.Proofs.AssemblyExecMixed
import Kernel.Proofs.FamilyExecPreQuiet
import Kernel.Proofs.FamilyWait4Strong
import Kernel.Proofs.RoleLoaderExecInodePhys
import Kernel.Proofs.FamilyVmMapLoggedPhys
import Kernel.Proofs.AssemblyStrongKernel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {o : StepObs} {i : Fin 16}

theorem slotStores_not_dma {p : Addr} {v : UInt8}
    (hit : SlotModel.UserCopy.Bulk.slotStores true i p v) : ¬ Direct.HighCert.Dma p := by
  intro d
  have lo := Nat.le_trans (c6iMetalLayout_slotBounds i).1 hit.2.1
  unfold Direct.HighCert.Dma at d
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem validatorEdge (b : PlatformState) (hw : valid w) (mem : restricted w a.cpu.external)
    (slot : i ≠ 0) (_edge : Edge e sig k a c o)
    (hit : Assembly.Slice.SlotTameK i SlotModel.HighCert.physKeep w e sig k a c o) :
    ExecEdge w e sig b k a c o ∧ RunService.QuietCpu e sig k a c o := by
  have model : BootPair.ModelReplay w e sig k a := hit.1.1.modelReplay mem
  obtain ⟨⟨trace,⟨⟨live,reads⟩,avoid⟩,skip,mx⟩,ctrl⟩ := hit
  have strong : Assembly.Slice.StrongTick w e sig b k a c o :=
    Assembly.Slice.StrongTick.secure ⟨trace,live⟩ ctrl model (reads slot)
      (SysTransition.park_before
        (fun p v m hp => avoid p v m (SlotModel.HighCert.physKeep_park hp)) trace.replays)
      (fun _ _ no _ => no.elim)
  have step := SysTransition.kernel_step (base := b) (D := fun _ => False)
    (J := SlotModel.UserCopy.Bulk.slotStores true i)
    ⟨trace,live⟩ hw (fun p v h hp => avoid p v h (SlotModel.HighCert.physKeep_park hp)) skip mx
    (fun _ _ h => slotStores_not_dma h) (fun _ _ h => SysTransition.slotNic hw h)
  refine ⟨⟨.inr (.inr ⟨⟨strong.1.1,step.rest,step.roles,step.skip,step.cpu,step.channel⟩,strong.2⟩),
    trace.descriptors,?_,trace.prior,mx,fun _ hp => trace.trace.present hp⟩,
    ⟨trace.priv.1,live.quiet.2.2,trace.cpuDma fun _ _ h => slotStores_not_dma h,
      trace.trace.registerStep⟩⟩
  cases trace with
  | issue s => exact s.data
  | pause s => exact pauseData s.slot

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
