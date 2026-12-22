import Kernel.Proofs.NicAdminCleanupTables
import Kernel.Proofs.FsRunPidPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.CleanupTables
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun (OrphanEntry)
open SlotModel.FaultDispatch (ExitStack)
open FsRun (RuntimeTables TableBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {y z u f : PlatformState} {i : Fin 16} {a ret : Addr} {t n m : Nat}

theorem span_present (h : Span e sig (SlotModel.KernelChecked w e sig) n u m f)
    (pu : Direct.Present u.cpu.external) : Direct.Present f.cpu.external := by
  induction h with
  | zero => exact pu
  | snoc _ _ chk _ => exact FsRun.history_present chk

theorem orphanSpans {code : BitVec 32} (entry : OrphanEntry w e i a ret y z)
    (scan : Span e sig (SlotModel.KernelChecked w e sig) t z n u)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (tail : Span e sig (SlotModel.KernelChecked w e sig) n u m f)
    (fr : Frame Inputs u.cpu.external f.cpu.external)
    (rt : RuntimeTables w z.cpu.external) : RuntimeTables w f.cpu.external := by
  have pf := span_present tail (span_present scan entry.machine.ready.present)
  have frame : Frame TableBytes z.cpu.external f.cpu.external :=
    (((SlotModel.ProcessRun.Orphan.result_fixed z.cpu.external i code).mono
      fun _ hp => tableBytes_orphan hp).trans
      (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp))).trans
      (fr.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp))
  refine rt.fields frame fun q lo hi _ => pf q ?_
  exact FsRun.Records.input ⟨by omega,by omega⟩

theorem exitTables {code : BitVec 32} (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z)
    (scan : Span e sig (SlotModel.KernelChecked w e sig) t z n u)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (tail : Span e sig (SlotModel.KernelChecked w e sig) n u m f)
    (fr : Frame Inputs u.cpu.external f.cpu.external)
    (rt : RuntimeTables w y.cpu.external) : RuntimeTables w f.cpu.external :=
  orphanSpans entry scan mem tail fr (orphanEntry ha entry rt)

end Kernel.Proofs.Direct.RunGuardCold.CleanupTables
