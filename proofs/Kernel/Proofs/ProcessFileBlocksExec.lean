import Kernel.Proofs.ProcessFileBlocksSweep
import Kernel.Proofs.ProcessFileBlocksReplies
import Kernel.Proofs.ProcessExecCommitRows

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open Kernel.Proofs.KernelObjects.Proc (inodeRefs)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun SlotModel.ProcessRun.Family
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.FsRecovery.Close (Room)
open FsRun (Metadata TableBytes Records)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {a ret : Addr} {x z : View} {s i : Fin 16}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {j l : Nat}

theorem CheckedBlocks.drop (old : CheckedBlocks m) (ha : ExitStack a)
    (small : (cwd m i).toNat < 256) : CheckedBlocks (dropCwd m i a) := by
  have := field_nat i (off := 724) (by decide)
  let t := memStore m (fieldAddr i 724) 0#32
  have first : CheckedBlocks t :=
    old.outside (store_frame m (fieldAddr i 724) 0#32 (by omega)) (.inl (by omega))
  let f := inodeRefs (cwd m i)
  have dec := first.header small (memLoad t f 32 - 1)
    (openRefs_addr small) (by decide) (by decide)
  have := ha.lo
  have := ha.hi
  have := ha.word
  exact dec.outside (store_frame _ (a-8) 0x200fbd#64 (by omega)) (.inr (by omega))

theorem CheckedBlocks.exit (old : CheckedBlocks x.ram) (ha : ExitStack a)
    (done : Released x i a ret z) : CheckedBlocks z.ram := by
  obtain ⟨y,hc,small,hd⟩ := done.trace
  have st := Room.next (n := 72) (exit_room ha)
  have pre : CheckedBlocks (closeRam x a) := by
    apply old.frame
    apply (close_frame ha x).mono
    intro p hp win
    have := ha.lo
    have := ha.word
    unfold Metadata Window at hp
    unfold Window at win
    omega
  have post := pre.closeAll hc.effect st
  exact (post.drop ha small).release small (st.inode (by decide)) hd.effect hd.ram

variable [Kernel.Proofs.NetworkConfig]

theorem CheckedBlocks.releaseVisit (old : CheckedBlocks b.cpu.external) (ha : ExitStack a)
    (visit : SlotModel.ReleaseVisit w e sig s i a ret j b l c) : CheckedBlocks c.cpu.external := by
  obtain ⟨z,done,mt⟩ := visit.entry.release
  have start : CheckedBlocks (view b).ram := old
  exact (start.exit ha done).frame (mt.mem.mono fun _ hp => Records.input (TableBytes.records (.inl hp)))

theorem CheckedBlocks.imageCall (old : CheckedBlocks d.cpu.external)
    (call : AtImageCall w e sig b i d l c) : CheckedBlocks c.cpu.external := by
  obtain ⟨y,z,t,sw,out,img,mt⟩ := call.route
  have beginSweep : CheckedBlocks y.ram := by
    rw [sw.ram]
    exact CheckedBlocks.framed (execCallFrame _ _) old
  have beginImage : CheckedBlocks t.ram := by
    rw [img.ram]
    exact CheckedBlocks.framed (execCallFrame _ _) (beginSweep.closeAll out.effect execSweepRoom)
  exact beginImage.frame (mt.mem.mono fun _ hp => Records.input (TableBytes.records (.inl hp)))

theorem CheckedBlocks.execTransfer : Exec.Transfer CheckedBlocks := by
  constructor
  · intro m n fr _ old
    exact old.read fr
  · intro w e sig b k i j a n l c _ call _ old
    exact old.imageCall call
  · intro w e sig j a l c i _ visit old
    exact old.releaseVisit (a := 0x123fe70) ⟨by decide,by decide⟩ visit

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
