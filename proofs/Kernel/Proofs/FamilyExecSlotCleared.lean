import Kernel.Proofs.FamilyExecCommitCleared
import Kernel.Proofs.FamilyExecCommitReplay
import Kernel.Proofs.FamilyExecSlotResetPlan
import Kernel.Proofs.FamilyExecSlotResetTrack
import Kernel.Proofs.RunServiceCounters
import Kernel.Proofs.FamilyExecSlotCopyVisitStack
import Kernel.Proofs.EgressRunPassive

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackRegs proc proc_nat tf tf_nat)
open Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {j l t k n u : Nat} {ip p : Addr} {m : Ram}

abbrev ExecQueueKeep (p : Addr) : Prop :=
  Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p

theorem ExecQueueKeep.input {p : Addr} (hp : ExecQueueKeep p) : Inputs p := by
  unfold ExecQueueKeep RunService.CounterBytes EgressRun.TxIndices Window at hp
  exact .inl (.inl ⟨by omega,by omega⟩)

theorem ExecQueueKeep.outside {p : Addr} (hp : ExecQueueKeep p) :
    Direct.Fill.outside 0x123fe40 (tf i) 176 p := by
  have := tf_nat i
  have := proc_nat i
  unfold ExecQueueKeep RunService.CounterBytes EgressRun.TxIndices Window at hp
  unfold Direct.Fill.outside Direct.Fill.away Window
  simp only [BitVec.reduceToNat]
  refine ⟨?_,?_⟩ <;> omega

theorem execQueuePush (m : Ram) (ret : Addr) :
    Frame ExecQueueKeep m (memStore m 0x123fe48 ret) := by
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro q hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold ExecQueueKeep RunService.CounterBytes EgressRun.TxIndices Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem ExecStackState.fillPlanQ (v : ExecStackState w e sig b i j a n u c)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecResetCall i (memLoad m 0x123fea8 64) (view c))
    (before : Frame (ExecResetKeep i) m c.cpu.external) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) (Direct.Fill.cost 176) u c
      (fun l f => ExecCleared w e sig b i j a m l f ∧
        Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p)
          c.cpu.external f.cpu.external) := by
  have plan := v.toExecKernelVisit.resetTrackPlanS cut hb call.trackS fun h =>
    h.frame.mono fun _ hp => hp.fill
  apply plan.weaken
  intro l f visit
  obtain ⟨z,out,mt⟩ := visit.result
  have zero : Bytes z.ram (tf i).toNat 176 (fun _ => 0) := by
    simpa [Direct.Fill.value,call.byte] using out.filled
  have base := proc_nat i
  have pos := tf_nat i
  have root := (out.frame.load (n := 64) (execTfRoot i)).trans (v.rootFrom cut)
  have area : Inside Inputs (proc i + 0x2d8) 8 := by
    have atRoot : (proc i + 0x2d8).toNat = (proc i).toNat + 728 := addr_sum _ 728 (by omega)
    exact ⟨by omega,by omega,fun _ lo hi => .inl (.inl ⟨by omega,by omega⟩)⟩
  have regs : StackRegs i 0x123fe40 z := ⟨out.sp,
    (out.regs 5 (by decide) (by decide)).trans call.bp,
    (out.regs 3 (by decide) (by decide)).trans call.bx⟩
  have keepQ : Frame ExecQueueKeep c.cpu.external f.cpu.external :=
    (out.frame.mono fun _ hp => ExecQueueKeep.outside hp).trans
      (mt.mem.mono fun _ hp => ExecQueueKeep.input hp)
  refine ⟨⟨visit.toExecKernelVisit,mt.pc.trans out.pc,execActualRegs regs mt,?_,?_,
    zero.frame mt.mem (by omega) (fun _ hp => execTfInput hp),
    (mt.mem.load area).trans root,before.trans visit.frame⟩,keepQ⟩
  · rw [mt.regs]
    exact (out.regs 14 (by decide) (by decide)).trans call.userPc
  · rw [mt.regs]
    exact (out.regs 15 (by decide) (by decide)).trans call.info

theorem ExecVectors.clearPlanQ (v : ExecVectors w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) (5 + Direct.Fill.cost 176) t d
      (fun l f => ExecCleared w e sig b i j a d.cpu.external l f ∧
        Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p)
          d.cpu.external f.cpu.external) := by
  have proof := execResetCall v.pc v.regs v.elfInfo
  have plan := v.toExecStackState.leafPlanS hb proof fun h => by
    rw [h.2]
    exact execStackWrite _ (.inl rfl)
  refine plan.bind ?_
  rintro u c ⟨next,_,z,⟨call,ram⟩,mt⟩
  have fr : Frame (ExecResetKeep i) d.cpu.external z.ram := by
    rw [ram]
    exact execResetPush _ _ _
  have frQ : Frame ExecQueueKeep d.cpu.external c.cpu.external := by
    have h0 : Frame ExecQueueKeep d.cpu.external z.ram := by
      rw [ram]
      exact execQueuePush _ _
    exact h0.trans (mt.mem.mono fun _ hp => ExecQueueKeep.input hp)
  exact (next.fillPlanQ cut hb (call.actual mt)
    (fr.trans (mt.mem.mono fun _ hp => ExecResetKeep.input hp))).weaken
      fun h => ⟨h.1,frQ.trans h.2⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
