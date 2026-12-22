import Kernel.Proofs.FamilyExecCommitMode
import Kernel.Proofs.FamilyExecSlotResetPlan
import Kernel.Proofs.FamilyExecSlotResetTrack
import Kernel.Proofs.FamilyExecSlotCleared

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

theorem ExecKernelVisit.resetLeafPlanS (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (proof : PhysicalJournal.Cert cost (view d) Q)
    (preserve : ∀ {z}, Q z → Frame (ExecResetKeep i) d.cpu.external z.ram) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) cost t d
      (ExecResetVisit w e sig b i j a d.cpu.external Q) := by
  have plan := Avoid.followOther (i := t)
    (Direct.NetRun.DenialVisit.Widen.input (fun _ hp => Journal.kept_input hp))
    (kernelHandler (sig := sig) hb.2.1) v.selected.ready v.selected.kernel proof (.refl _)
  apply (plan.history.map (Q := ExecStackTickS i w e sig) fun _ _ _ _ _ h => .inl h).weaken
  rintro l f ⟨path,_,ready,kernel,kept,data,_,z,post,mt⟩
  have fr := (preserve post).trans (mt.mem.mono fun _ hp => ExecResetKeep.input hp)
  have steps := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1.1.kernel
  have sel := v.selected
  have selected : Selected w e i f :=
    ⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image (execResetTables fr),
      kept.root.trans sel.root,KernelChecked.memory steps sel.ready ready kept sel.memory,
      by rw [data.debugctl]; exact sel.off⟩
  have advance := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s => execLeafAdvance s hb.1
  exact ⟨v.resetAdvance hb advance selected data (fr.mono fun _ => .inl)
    (fun u => .inl (execResetBreak fr u)),fr,z,post,mt⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem execLiveBounds {p : Addr} (hp : (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) p) :
    0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
  rcases hp with h | h | h
  · unfold Window at h; omega
  · change Window 0x62a9e8 4 p at h
    unfold Window at h; omega
  · change Window 0x62a9e4 4 p at h
    unfold Window at h; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execLiveInput {p : Addr} (hp : (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) p) : Inputs p := by
  have b := execLiveBounds hp
  exact SlotModel.Workspace.input (.inl (by omega))

theorem ExecCleared.storePlanQ (v : ExecCleared w e sig b i j a m t d) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) 11 t d (fun l f =>
      ExecFxCall w e sig b i j a m l f ∧ Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) d.cpu.external f.cpu.external) := by
  have sp := v.frame.load (n := 64) execResetSaved
  have proof := execResetStores v.pc v.regs v.entry sp
  have plan := v.toExecKernelVisit.resetLeafPlanS hb proof fun h =>
    (h.frame exec_stack.scratch).mono fun _ hp => ⟨hp.stack,hp.outside⟩
  apply plan.weaken
  intro l f out
  obtain ⟨z,call,mt⟩ := out.result
  have saved := call.saved exec_stack.scratch v.zero v.root
  have live : Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) d.cpu.external f.cpu.external := by
    intro p hp
    have bd := execLiveBounds hp
    have := proc_nat i
    have := i.isLt
    refine (mt.mem p (execLiveInput hp)).trans ((call.frame exec_stack.scratch) p ?_)
    unfold OutsideReset ContextRegion SavedRegion Window
    simp only [BitVec.reduceToNat]
    omega
  refine ⟨⟨out.toExecKernelVisit,execFxArgs call mt,?_,?_,?_,
    saved.frame (mt.mem.mono fun _ hp => execContextInput (i := i) (.inl hp)),
    v.frame.trans out.frame⟩,live⟩
  · rw [mt.regs]
    exact (call.regs 5 (by decide) (by decide)).trans v.regs.bp
  · rw [mt.regs]
    exact (call.regs 3 (by decide) (by decide)).trans v.regs.bx
  · rw [mt.regs]
    exact (call.regs 15 (by decide) (by decide)).trans v.info

theorem ExecFxCall.returnPlanQ (v : ExecFxCall w e sig b i j a m t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) (Direct.HighCopy.cost 512) t d (fun l f =>
      ExecFxReturned w e sig b i j a m l f ∧ Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) d.cpu.external f.cpu.external) := by
  have code := v.selected.ready.code
  have run := execFxTrackS v.call (w := w) hb.1 code v.selected.ready.present
  have plan := v.toExecKernelVisit.resetTrackPlanS cut hb run fun h => execFxFrame h
  apply plan.weaken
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

theorem ExecVectors.fxPlanQ (v : ExecVectors w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig)
      ((5 + Direct.Fill.cost 176) + (11 + Direct.HighCopy.cost 512)) t d (fun l f =>
        ExecFxReturned w e sig b i j a d.cpu.external l f ∧
          Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) d.cpu.external f.cpu.external) := by
  apply (v.clearPlanQ cut hb).bind
  intro l c h
  obtain ⟨clear,fr₁⟩ := h
  have inner : Resume.PlanCost e sig (ExecStackTickS i w e sig) (11 + Direct.HighCopy.cost 512) l c
      (fun l' f => ExecFxReturned w e sig b i j a d.cpu.external l' f ∧
        Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) c.cpu.external f.cpu.external) :=
    (clear.storePlanQ hb).bind fun call =>
      (call.1.returnPlanQ cut hb).weaken fun ret => ⟨ret.1,call.2.trans ret.2⟩
  exact inner.weaken fun ret => ⟨ret.1,fr₁.trans ret.2⟩

theorem ExecFxReturned.indexPlanQ (v : ExecFxReturned w e sig b i j a m t d)
    (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) 6 t d (fun l f =>
      ExecIndexed w e sig b i j a m l f ∧ Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) d.cpu.external f.cpu.external) := by
  have run := execModeIndex v.pc v.regs.bx
  have plan := v.toExecKernelVisit.resetLeafPlanS hb run fun h =>
    h.frame.mono fun _ hp hit => hp.outside (.inr (.inr hit))
  apply plan.weaken
  intro l f out
  obtain ⟨z,h,mt⟩ := out.result
  have regs : StackRegs i 0x123fe40 z :=
    ⟨(h.regs 4 (by decide) (by decide)).trans v.regs.sp,
      (h.regs 5 (by decide) (by decide)).trans v.regs.bp,
      (h.regs 3 (by decide) (by decide)).trans v.regs.bx⟩
  have live : Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) d.cpu.external f.cpu.external := by
    intro p hp
    have bd := execLiveBounds hp
    have := proc_nat i
    have := i.isLt
    refine (mt.mem p (execLiveInput hp)).trans (h.frame p ?_)
    unfold Window
    omega
  refine ⟨⟨out.toExecKernelVisit,mt.pc.trans h.pc,execActualRegs regs mt,?_,by rw [mt.regs,h.slot],
    (h.context v.saved v.fx).frame (mt.mem.mono fun _ hp => execContextInput hp),
    v.frame.trans out.frame⟩,live⟩
  rw [mt.regs]
  exact (h.regs 15 (by decide) (by decide)).trans v.info

theorem ExecVectors.resetPlanQ (v : ExecVectors w e sig b i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) execResetCost t d (fun l f =>
      ExecIndexed w e sig b i j a d.cpu.external l f ∧
        Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p) d.cpu.external f.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  exact (v.fxPlanQ cut here.boot).bind fun fx =>
    (fx.1.indexPlanQ here.boot).weaken fun out => ⟨out.1,fx.2.trans out.2⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
