import Kernel.Proofs.ProcessFilesDomainClose
import Kernel.Proofs.ProcessExecCommitRows

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open Kernel.Proofs.KernelObjects.Proc (inodeRefs)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun (cwd dropCwd openRefs_addr exit_room Released closeRam close_frame)
open SlotModel.ProcessRun.Family (AtImageCall execSweepRoom execCallFrame)
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.FsRecovery.Close (Room)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {a ret : Addr} {x z : View} {s i : Fin 16}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {j l : Nat}

theorem Domain.drop (old : Domain m) (ha : ExitStack a)
    (small : (cwd m i).toNat < 256) : Domain (dropCwd m i a) := by
  have := field_nat i (off := 724) (by decide)
  let t := memStore m (fieldAddr i 724) 0#32
  have first : Domain t :=
    old.outside (store_frame m (fieldAddr i 724) 0#32 (by omega)) (.inl (by omega))
  let f := inodeRefs (cwd m i)
  have dec := first.store small (memLoad t f 32 - 1) (openRefs_addr small)
    (by decide) (.inr (.inl (by decide)))
  exact dec.saved ((exit_room ha).inode (by decide)) 0x200fbd

theorem Domain.exit (old : Domain x.ram) (ha : ExitStack a)
    (done : Released x i a ret z) : Domain z.ram := by
  obtain ⟨y,hc,small,hd⟩ := done.trace
  have room := Room.next (n := 72) (exit_room ha)
  have start : Domain (closeRam x a) := by
    refine domainFramed ((close_frame ha x).mono ?_) old
    intro p hp win
    have := ha.lo
    have := ha.word
    unfold FsRun.Records at hp
    unfold Window at win
    omega
  have after := start.closeAll hc.effect room
  exact (after.drop ha small).release small (room.inode (by decide)) hd.effect hd.ram

variable [Kernel.Proofs.NetworkConfig]

theorem Domain.releaseVisit (old : Domain b.cpu.external) (ha : ExitStack a)
    (visit : SlotModel.ReleaseVisit w e sig s i a ret j b l c) : Domain c.cpu.external := by
  obtain ⟨z,done,mt⟩ := visit.entry.release
  have start : Domain (view b).ram := old
  exact (start.exit ha done).actual mt

theorem Domain.imageCall (old : Domain d.cpu.external)
    (call : AtImageCall w e sig b i d l c) : Domain c.cpu.external := by
  obtain ⟨y,z,t,sw,out,img,mt⟩ := call.route
  have start : Domain y.ram := by
    rw [sw.ram]
    exact domainFramed (execCallFrame _ _) old
  have launch : Domain t.ram := by
    rw [img.ram]
    exact domainFramed (execCallFrame _ _) (start.closeAll out.effect execSweepRoom)
  exact launch.actual mt

theorem Domain.execTransfer : Exec.Transfer Domain := by
  constructor
  · intro m n fr _ old
    exact old.read fr
  · intro w e sig b k i j a n l c _ call _ old
    exact old.imageCall call
  intro w e sig j a l c i _ visit old
  exact old.releaseVisit (a := 0x123fe70) ⟨by decide,by decide⟩ visit

theorem Domain.execUnmodified : Regular.AtResult Domain Exec.Unmodified := by
  intro w e sig b j i n ip t c _ _ stop old
  exact old.read stop.1

theorem Domain.execCommit : Regular.AtResult Domain Exec.CommitStop := by
  intro w e sig b j i n ip t c _ _ stop old
  obtain ⟨_,_,_,_,_,kept⟩ := stop
  exact old.read kept.1

end Kernel.Proofs.Direct.ProcessFiles
