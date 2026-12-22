import Kernel.Proofs.RunGuardRecurringRejectCode
import Kernel.Proofs.AssemblySliceFaultRoot
import Kernel.Proofs.ScheduleRunRoundDrive
import Kernel.Proofs.UserFaultOrphanScan
import Kernel.Proofs.UserFaultCheckedResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open SlotModel (KernelChecked KernelState)
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.ProcessRun (OrphanEntry exitStatus)
open SlotModel.Schedule (RoundEntry scanFirst prior_of_scan)
open SlotModel.SysTransition (Reschedule RestoreRoot)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z u d : PlatformState} {k l cost t : Nat} {i : Fin 16} {ret : Addr}

theorem rejectRestoreRoot (out : OrphanEntry w e i 0x123ff00 0x200dc1 y z)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y))) d.cpu.external) :
    RestoreRoot d.cpu.external none := by
  obtain ⟨_,released,clean⟩ := out.cleanup
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have layout := clean.paging stack released.paging
  have keep := SlotModel.ProcessRun.Orphan.result_fixed z.cpu.external i (exitStatus (view y))
  have cur : memLoad d.cpu.external 0x20d1f0 32 = memLoad z.cpu.external 0x20d1f0 32 := by
    refine (mem.load (a := 0x20d1f0) (n := 32) (by direct_bounds)).trans (keep.load ?_)
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at hi
    unfold SlotModel.ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  have word : memLoad d.cpu.external 0x20d010 64 = memLoad z.cpu.external 0x20d010 64 := by
    refine (mem.load (a := 0x20d010) (n := 64) (by direct_bounds)).trans (keep.load ?_)
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at hi
    unfold SlotModel.ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  refine ⟨cur.trans out.slot,word.trans ?_,True.intro⟩
  rw [PrepMap.load64 _ (by decide)]
  exact layout.root.value

structure RejectedPick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (ret : Addr) (k : Nat) (x : PlatformState)
    (amount m : Nat) (d : PlatformState) : Prop where
  history : ∃ cost t z n u,
    RejectedOrphan w e sig b i ret k x cost t z ∧
    Span e sig (KernelChecked w e sig) t z n u ∧
    t + (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5)) ≤ n ∧
    Span e sig (KernelChecked w e sig) n u m d ∧ n+11 ≤ m ∧
    Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i 11) u.cpu.external ∧
    Frame Inputs u.cpu.external d.cpu.external ∧
    amount = cost + (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 11)
  checked : Span e sig (CheckedTick w e sig b) k x m d
  elapsed : k+amount ≤ m
  ready : SlotModel.Ready w e d
  kernel : KernelState d
  prior : UserRun.Prior sig m d
  root : d.cpu.CR3 = c6iMetalLayout.kernelPml4
  restore : RestoreRoot d.cpu.external none
  start : RoundEntry 0x2071d0 (view d)
  first : scanFirst d.cpu.external = 0
  image : UserState.Image d.cpu.external
  memory : UserRun.UserMemory d.cpu.external
  live : ∃ l y, RejectedExit w e sig b i ret k x l y ∧
    ∀ s, Transport.live ProcessRun.lm d s ↔ s ≠ i ∧ Transport.live ProcessRun.lm y s
  registered : RunService.Registration e sig b m d
  covered : CoveredPrefix e sig b m
  actual : traceWith e sig b m = d

end Kernel.Proofs.Direct.RunGuardCold
