import Kernel.Proofs.ProcessFileRegularLiveReleaseClose
import Kernel.Proofs.AssemblySliceCostRelease

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Proc (inodeRefs)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun (cwd dropCwd openRefs_addr exit_room Released closeRam close_frame)
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.FsRecovery.Close (Room)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {a ret : Addr} {x z : View} {s i : Fin 16}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j l : Nat}

theorem Parents.drop (old : Parents m) (ha : ExitStack a)
    (small : (cwd m i).toNat < 256) : Parents (dropCwd m i a) := by
  have := field_nat i (off := 724) (by decide)
  let t := memStore m (fieldAddr i 724) 0#32
  have first : Parents t :=
    old.storeOutside (a := fieldAddr i 724) 0#32 (by omega) (.inl (by omega))
  let f := inodeRefs (cwd m i)
  have dec := first.store small (memLoad t f 32 - 1) (openRefs_addr small)
    (by decide) (.inr (.inl (by decide)))
  exact saveParents dec ((exit_room ha).inode (by decide)) 0x200fbd

theorem Parents.exit (old : Parents x.ram) (ha : ExitStack a)
    (done : Released x i a ret z) : Parents z.ram := by
  obtain ⟨y,closed,small,dropped⟩ := done.trace
  have room := Room.next (n := 72) (exit_room ha)
  have start : Parents (closeRam x a) := by
    refine framedParents ((close_frame ha x).mono ?_) old
    intro p hp win
    have := ha.lo
    have := ha.word
    unfold FsRun.Records at hp
    unfold Window at win
    omega
  have after : Parents y.ram := start.closeAll closed.effect room
  exact inodePutParents (after.drop ha small) small (room.inode (by decide))
    dropped.effect dropped.ram

variable [Kernel.Proofs.NetworkConfig]

theorem Parents.releaseVisit (old : Parents b.cpu.external) (ha : ExitStack a)
    (visit : SlotModel.ReleaseVisit w e sig s i a ret j b l c) : Parents c.cpu.external := by
  obtain ⟨z,done,mt⟩ := visit.entry.release
  have start : Parents (view b).ram := old
  exact (start.exit ha done).actual mt

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
