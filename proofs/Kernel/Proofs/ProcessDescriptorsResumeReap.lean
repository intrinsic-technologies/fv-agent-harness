import Kernel.Proofs.ProcessSwitchSurvivor
import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint
import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.FsRunReply

namespace Kernel.Proofs.Direct.ProcessDescriptors.ResumeCells
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.SysTransition (AtBadExit)
open SlotModel.ProcessRun (fdBytes OrphanEntry)
open SlotModel.ProcessRun.Orphan (result result_fixed fixed)
open SlotModel.FsRecovery.Close (Retains)
open FsRun (TableBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 580000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z u f : PlatformState} {i v : Fin 16} {k l m : Nat} {ret a : Addr}

private theorem rejectedTables {t : View} (bad : AtBadExit i ret (view x) t)
    (mt : Matches t (view y)) : Frame TableBytes x.cpu.external y.cpu.external := by
  obtain ⟨_,_,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  intro q hp
  have upper := hp.records.2
  have away : ¬ Window 0x123ff28 40 q := by unfold Window; omega
  exact (mt.mem q hp.records.input).trans ((stack q away).trans (restore.frame q (hp.restore i)))

variable [Kernel.Proofs.NetworkConfig]

private theorem cleanup (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z) :
    Retains y.cpu.external z.cpu.external := by
  obtain ⟨_,start,clean⟩ := entry.cleanup
  obtain ⟨_,rel,mt⟩ := start.release
  refine (rel.retains ha).trans (Retains.of_frame ?_)
  refine Frame.trans (mt.mem.mono (Q := TableBytes) fun _ hp => hp.records.input)
    (clean.effect.frame.mono ?_)
  intro p hp
  have owner : p.toNat < 0x20d010 ∨ 0x20d210 ≤ p.toNat := by
    rcases hp with (h | h) | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    all_goals first | omega | (unfold Window at h; omega)
  have high := hp.records.2
  have sep := hp.away i
  have := ha.lo
  have := ha.bottom
  have := UserMap.count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  refine ⟨hp.records.input,?_⟩
  unfold UserMap.leaves Window
  omega

private theorem fromExit {code : BitVec 32} (ha : ExitStack a)
    (entry : OrphanEntry w e i a ret y z)
    (mem : Frame Inputs (result z.cpu.external i code) u.cpu.external)
    (pop : Frame Inputs u.cpu.external f.cpu.external) (ne : v ≠ i) :
    Frame (fdBytes v) y.cpu.external f.cpu.external ∧ Retains y.cpu.external f.cpu.external := by
  have after : Frame TableBytes z.cpu.external f.cpu.external := by
    refine Frame.trans ((result_fixed z.cpu.external i code).mono ?_)
      ((mem.trans pop).mono fun _ hp => hp.records.input)
    intro p hp
    unfold fixed
    constructor
    · intro t
      have := hp.away t
      unfold Window
      omega
    have := hp.away i
    unfold Window
    omega
  exact ⟨((ReapTables.orphan ha entry).other v ne).trans
    (after.mono fun _ hp => .inr (.inl ⟨v,hp⟩)),(cleanup ha entry).trans (Retains.of_frame after)⟩

theorem rejectedCells (h : RejectedPick w e sig b i ret k x m l y) (ne : v ≠ i) :
    Frame (fdBytes v) x.cpu.external y.cpu.external ∧ Retains x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,u,orphan,_,_,_,_,mem,pop,_⟩ := h.history
  obtain ⟨_,a,_,_,ex,_,_,_,_,entry,_⟩ := orphan.history
  obtain ⟨_,bad,hit⟩ := ex.restore
  have pre := rejectedTables (x := x) (y := a) bad hit
  obtain ⟨cells,files⟩ := fromExit (u := u) (f := y) ⟨by decide,by decide⟩ entry mem pop ne
  exact ⟨(pre.mono fun _ hp => .inr (.inl ⟨v,hp⟩)).trans cells,(Retains.of_frame pre).trans files⟩

theorem trapCells {g : PlatformState} {q : Nat}
    (h : TrapFailure w e sig b x i ret l f m g) (s : TrapReaped w e sig i m g q y) (ne : v ≠ i) :
    Frame (fdBytes v) f.cpu.external y.cpu.external ∧ Retains f.cpu.external y.cpu.external := by
  obtain ⟨_,bad,hit⟩ := h.out
  obtain ⟨_,_,_,u,sweep,_,_,mem,_,_,pop⟩ := s.history
  have pre := rejectedTables (x := f) (y := g) bad hit.ordinary
  obtain ⟨cells,files⟩ := fromExit (u := u) (f := y) ⟨by decide,by decide⟩ sweep.out mem pop ne
  exact ⟨(pre.mono fun _ hp => .inr (.inl ⟨v,hp⟩)).trans cells,(Retains.of_frame pre).trans files⟩

end Kernel.Proofs.Direct.ProcessDescriptors.ResumeCells
