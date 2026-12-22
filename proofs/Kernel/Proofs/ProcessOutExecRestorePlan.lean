import Kernel.Proofs.ProcessOutExecResetPlan
import Kernel.Proofs.FamilyExecSlotRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open Direct.RoleLoader (StackRegs proc proc_nat exec_stack OutsideReset ContextRegion SavedRegion)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d : PlatformState} {j t k n cost : Nat} {ip : Addr} {Q : View → Prop} {m : Ram}

theorem ExecFxCall.returnMeta (v : ExecFxCall w e sig b i j a m t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    ProcessOutside.Exec.Cost e sig (ExecStackTickS i w e sig) (Direct.HighCopy.cost 512) t d (fun l f =>
      ExecFxReturned w e sig b i j a m l f ∧ Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) d.cpu.external f.cpu.external) := by
  have code := v.selected.ready.code
  have run := execFxTrackMeta v.call (w := w) hb.1 code v.selected.ready.present
  have plan := v.toExecKernelVisit.resetTrackMeta cut hb run fun h => execFxFrame h
  apply ProcessOutside.Exec.Cost.weaken plan
  intro l f out
  obtain ⟨z,copy,mt⟩ := out.result
  have regs : StackRegs i 0x123fe40 z := ⟨copy.sp,
    (copy.regs 5 (by decide) (by decide)).trans v.bp,
    (copy.regs 3 (by decide) (by decide)).trans v.bx⟩
  have live : Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) d.cpu.external f.cpu.external := by
    intro p hp
    have bd := execLiveBounds hp
    have := proc_nat i
    have := i.isLt
    refine (mt.mem p (execLiveInput hp)).trans (copy.frame p ?_)
    unfold Direct.HighCopy.outside Window
    simp only [BitVec.reduceToNat]
    omega
  refine ⟨⟨out.toExecKernelVisit,mt.pc.trans copy.pc,execActualRegs regs mt,?_,
    (execFxSaved copy v.saved).frame (mt.mem.mono fun _ hp => execContextInput (i := i) (.inl hp)),
    execFxActual (execFxCopied code copy) mt,v.frame.trans out.frame⟩,live⟩
  rw [mt.regs]
  exact (copy.regs 15 (by decide) (by decide)).trans v.info

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

copy_replay Kernel.Proofs.ProcessOutExecPlans [
  Kernel.Proofs.Direct.Resume.PlanCost => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.bind => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.bind,
  Kernel.Proofs.Direct.Resume.PlanCost.here => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.here,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.map => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.mapState => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.mapState,
  Kernel.Proofs.Direct.Resume.PlanCost.recount => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.recount,
  Kernel.Proofs.Direct.Resume.PlanCost.history => Kernel.Proofs.Direct.ProcessOutside.Exec.Cost.history,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry => Kernel.Proofs.Direct.ProcessOutside.Exec.costCarry,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable => Kernel.Proofs.Direct.ProcessOutside.Exec.bindVariable,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.Cert,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.leafPlan => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.execLeafPlan,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.resetTrackPlanS => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.resetTrackMeta,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.resetLeafPlanS => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.resetLeafMeta,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.finishLeafPlanS => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.finishLeafMeta,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.copyPlanS => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.copyPlanMeta,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecResetCall.trackS => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecResetCall.trackMeta,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecFxCall.returnPlanQ => Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecFxCall.returnMeta,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execStringCall => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execStringCall,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execStringBack => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execStringBack,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execVectorCallP => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execVectorCallP,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execVectorBack => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execVectorBack,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execResetCall => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execResetCall,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execResetStores => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execResetStores,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execModeIndex => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execModeIndex,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execOwnerCall => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execOwnerCall,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execBreakStores => Kernel.Proofs.ProcessOutExecLeaves.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execBreakStores
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecMapped.stackPlanQ
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecVectors.resetPlanQ
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecIndexed.ownerPlanQ
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecSegmented.breakPlanQ
