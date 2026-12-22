import Kernel.Proofs.FamilyExecCommitOrphan
import Kernel.Proofs.RunServiceCounters
import Kernel.Proofs.EgressRunRank

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {f z d : PlatformState} {l t n : Nat} {p : Addr}

theorem execQueueRange
    (h : Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) :
    0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
  rcases h with h | h | h
  · unfold Window at h
    omega
  · unfold RunService.CounterBytes Window at h
    omega
  · unfold EgressRun.TxIndices Window at h
    omega

theorem execQueueInput
    (h : Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) : Inputs p := by
  have := execQueueRange h
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

variable [Kernel.Proofs.NetworkConfig]

theorem ExecOrphan.queueFrame (h : ExecOrphan w e sig i l f t z) :
    Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p)
      f.cpu.external z.cpu.external := by
  have ha : FaultDispatch.ExitStack 0x123fe70 := ⟨by decide,by decide⟩
  obtain ⟨_,entry,clean⟩ := h.entry.cleanup
  obtain ⟨_,rel,mt⟩ := entry.release
  refine Frame.trans ((rel.frame ha).mono ?_) (Frame.trans
    (mt.mem.mono fun _ hp => execQueueInput hp) (clean.effect.frame.mono ?_))
  · intro q hp
    have := execQueueRange hp
    have := ha.lo
    have := i.isLt
    unfold SlotModel.ProcessRun.releaseFixed SlotModel.FsRecovery.Close.OutsideTable Window
    exact ⟨by omega,by omega,by omega,by omega⟩
  · intro q hp
    have := ha.lo
    have := ha.bottom
    have := UserMap.count_nat i
    have := (SlotInit.bounds i 3 (by decide)).1
    have := execQueueRange hp
    refine ⟨execQueueInput hp,?_⟩
    unfold UserMap.leaves Window
    omega

theorem ExecReturned.queueFrame (r : ExecReturned w e sig i f t z n d) :
    Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p)
      z.cpu.external d.cpu.external := by
  obtain ⟨_,_,scan,_,_,fr⟩ := r.route
  refine Frame.trans ((SlotModel.ProcessRun.Orphan.result_fixed _ i (exitStatus (view f))).mono ?_)
    ((scan.mem.trans fr).mono fun _ hp => execQueueInput hp)
  intro q hp
  have := execQueueRange hp
  have := i.isLt
  unfold SlotModel.ProcessRun.Orphan.fixed Window
  exact ⟨fun u => by have := u.isLt; omega,by omega⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
