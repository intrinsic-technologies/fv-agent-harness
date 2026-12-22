import Kernel.Proofs.FamilyExecCommitResetAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.SlotModel.SysTransition (costCarry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d f : PlatformState} {j l t k cost : Nat} {ip : Addr} {Q : View → Prop} {m r : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem execResetTables (fr : Frame (ExecResetKeep i) m r) : Frame BootPT.area m r :=
  fr.mono fun _ hp => .inl (.inr (.inr (.inr (.inr hp))))

structure ExecResetVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState)
    (m : Ram) (Q : View → Prop) (l : Nat) (f : PlatformState) : Prop
    extends ExecKernelVisit w e sig b i j a l f where
  frame : Frame (ExecResetKeep i) m f.cpu.external
  result : ∃ z, Q z ∧ Matches z (view f)

theorem ExecKernelVisit.resetTrackPlan (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b)
    (run : HighCert.ATrackX w (i ≠ 0) HighCert.physKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) cost (view d) Q)
    (preserve : ∀ {z}, Q z → Frame (ExecResetKeep i) d.cpu.external z.ram) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d
      (ExecResetVisit w e sig b i j a d.cpu.external Q) := by
  have ready := HighCert.Ready.ofImage v.selected.ready v.selected.image v.resources.dma
  have plan := run.follow (i := t) (UserCopy.Bulk.slotStores.protects hb.1 true i)
    (kernelHandler (sig := sig) hb.2.1) ready v.selected.kernel (.refl _) (.refl _)
    (HighCert.policyBacking d.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun pause => Selected.physPauseAvoid pause)
  have carried := costCarry
    (X := fun q z _ _ => BootPair.ModelReplay w e sig q z ∧ z.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    plan ⟨v.available cut,v.selected.root⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.root.trans cur.2⟩)
  have typed := carried.map (Q := ExecCopyTick i w e sig) fun _ _ _ _ _ h =>
    ⟨⟨h.1.1,h.2⟩,h.1.2⟩
  apply (typed.history.map (Q := ExecStackTick i w e sig) fun _ _ _ _ _ h => .inr h).weaken
  intro l f out
  have path := out.1
  obtain ⟨rd,kern,keep,data,z,post,mt,_⟩ := out.2.2.1.2
  have fr := (preserve post).trans (mt.direct.mem.mono fun _ hp => ExecResetKeep.input hp)
  have image := rd.toReady.image v.selected.image (execResetTables fr)
  have sec := path.map (Q := HighCert.KernelSecure (fun _ => False)
    (UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ s => s.1.tame.secure
  have sel := HighCert.KernelSecure.selected sec v.selected rd.toReady kern keep data image
  have steps := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s =>
    ExecElfTick.advance s.1.tame hb.1
  exact ⟨v.resetAdvance hb steps sel data (fr.mono fun _ => .inl)
    (fun u => .inl (execResetBreak fr u)),fr,z,post,mt.direct⟩

theorem ExecKernelVisit.resetLeafPlan (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (proof : PhysicalJournal.Cert cost (view d) Q)
    (preserve : ∀ {z}, Q z → Frame (ExecResetKeep i) d.cpu.external z.ram) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d
      (ExecResetVisit w e sig b i j a d.cpu.external Q) := by
  have plan := Avoid.followOther (i := t)
    (Direct.NetRun.DenialVisit.Widen.input (fun _ hp => Journal.kept_input hp))
    (kernelHandler (sig := sig) hb.2.1) v.selected.ready v.selected.kernel proof (.refl _)
  apply (plan.history.map (Q := ExecStackTick i w e sig) fun _ _ _ _ _ h => .inl h).weaken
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

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
