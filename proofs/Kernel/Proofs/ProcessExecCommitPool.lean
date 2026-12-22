import Kernel.Proofs.ProcessExecCommitResult
import Kernel.Proofs.AssemblyExecBody
import Kernel.Proofs.RunGuardPhysicalCleanupPlan

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open SlotModel.ProcessRun.ExecPre (pool_stable)
open SlotModel.Selected (traceFrame)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c d : PlatformState} {k l : Nat} {o : StepObs}
  {K : Addr → Prop} {P : Ram → Prop} {C : Check}

private theorem slotsApart {p : Addr} (hp : c6iMetalLayout.ramfsPool.contains p)
    (hs : (c6iMetalLayout.slotRange i).contains p) : False := by
  have bound := Nat.le_trans (c6iMetalLayout_slotBounds i).1 hs.1
  have hi : p.toNat < 47 * 2^30 := hp.2
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem bodyPool (hw : valid w) (hit : ExecBodyStep w e sig b i k c d o) :
    Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external := by
  rcases hit with (leaf | reload) | (leaf | ⟨r,hr,page⟩) | ((leaf | copy) | seg)
  · exact (SlotModel.ClockRow.checkedOutside leaf.1.1.kernel).mono fun _ hp => poolOutside hw hp
  · exact reload.1.frame.mono fun _ hp => pool_stable hw hp
  · exact (SlotModel.ClockRow.checkedOutside leaf.1.1.kernel).mono fun _ hp => poolOutside hw hp
  · have tr := (execMapTame page.phys).1.1.1
    refine traceFrame tr ?_ (fun _ hp => pool_stable hw hp)
    intro p v mem hp
    have out := poolOutside hw hp
    obtain ⟨j,hj,rfl,_⟩ := tr.trace.journal mem out.2 out.1.1
    apply slotsApart (i := i) hp
    have small := Direct.RoleLoader.stack_small hr
    apply small.frame_byte i
    have := small.frame_hi i
    unfold Window bump
    rw [addr_sum _ _ (by omega)]
    omega
  · exact (SlotModel.ClockRow.checkedOutside leaf.1.1.kernel).mono fun _ hp => poolOutside hw hp
  · have tr := (ExecElfTick.secure (ExecCopyTickS.old copy).1.tame).kernel
    refine traceFrame tr ?_ (fun _ hp => pool_stable hw hp)
    intro p v mem hp
    have out := poolOutside hw hp
    exact slotsApart (i := i) hp (tr.trace.journal mem out.2 out.1.1).2
  · exact seg.1.1.1.toStartCheck.outside.mono fun _ hp => poolOutside hw hp

theorem trapPool (hw : valid w) (s : SlotModel.Trap.Checked w e sig k c d o) :
    Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external := by
  apply s.outside.mono
  intro p hp
  refine ⟨pool_stable hw hp,?_⟩
  rintro (ws | ist)
  · exact (poolOutside hw hp).2 ws
  have lo : 0x100000000 ≤ p.toNat := hp.1
  unfold SlotModel.Trap.Ist at ist
  omega

theorem cleanupPool (hw : valid w) (hit : CleanupEvent w e sig k c d o) :
    Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external := by
  cases hit with
  | event h =>
    cases h with
    | regular s => exact trapPool hw s.control.1.1.1.1
    | reload wr => exact wr.frame.mono fun _ hp => pool_stable hw hp
  | switch s => exact s.stable.mono fun _ hp => pool_stable hw hp
  | clear s => exact trapPool hw s.detail.control.1.1.1.1

def Passive (P : Ram → Prop) (K : Addr → Prop) : Prop :=
  ∀ {m n}, Frame Registry.fileBytes m n → Frame K m n →
    Frame c6iMetalLayout.ramfsPool.contains m n → P m → P n

theorem passiveMetadata (move : Transfer P) : Passive P FsRun.Metadata := by
  intro m n files md pool
  refine move.frame ?_ pool
  rintro p ((header | fd | ofile | pipe) | row)
  · exact md p header
  · exact files p (.inl fd)
  · obtain ⟨q,hq⟩ := ofile
    unfold Window at hq
    exact files p (.inr ⟨by omega,by omega⟩)
  · obtain ⟨q,hq⟩ := pipe
    unfold Window at hq
    exact files p (.inr ⟨by omega,by omega⟩)
  · exact files p (.inr ⟨row.1,by omega⟩)

theorem bodyMove (pass : Passive P K) (hw : valid w)
    (span : Span e sig (WithBytes K (ExecBodyStep w e sig b i)) k a l c) :
    P a.cpu.external → P c.cpu.external := by
  intro old
  exact span.fold (fun _ y => P y.cpu.external) old fun _ _ _ _ prev _ hit =>
    pass ((ExecBodyStep.kept hw hit.1).mono (fun _ h => .inr h)) hit.2 (bodyPool hw hit.1) prev

theorem cleanupMove (pass : Passive P K) (hw : valid w)
    (span : Span e sig (WithBytes K (CleanupEvent w e sig)) k a l c) :
    P a.cpu.external → P c.cpu.external := by
  intro old
  exact span.fold (fun _ y => P y.cpu.external) old fun _ _ _ _ prev _ hit =>
    pass ((hit.1.frame hw).mono (fun _ h => .inl (.inr h))) hit.2 (cleanupPool hw hit.1) prev

end Kernel.Proofs.Direct.ProcessFiles.Exec
