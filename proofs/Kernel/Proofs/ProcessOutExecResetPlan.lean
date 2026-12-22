import Kernel.Proofs.ProcessOutExecResetTrack
import Kernel.Proofs.FamilyExecSlotResetPlan
import Kernel.Proofs.FamilyExecSlotFx
import Kernel.Proofs.FamilyExecSlotOwner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open ProcessOutside.Exec (Cost costCarry BeforeMeta)
open Assembly.Slice (SlotTameS)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d : PlatformState} {j k t cost : Nat} {ip : Addr} {Q : View → Prop} {o : StepObs}

theorem ExecKernelVisit.resetTrackMeta (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (run : HighCert.FileTrack (fun _ => True) w (i ≠ 0) HighCert.execKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) cost (view d) Q)
    (preserve : ∀ {z}, Q z → Frame (ExecResetKeep i) d.cpu.external z.ram) :
    Cost e sig (ExecStackTickS i w e sig) cost t d
      (ExecResetVisit w e sig b i j a d.cpu.external Q) := by
  have ready := HighCert.Ready.ofImage v.selected.ready v.selected.image v.resources.dma
  have wide := HighCert.FileTrack.follow (i := t) run (UserCopy.Bulk.slotStores.protects hb.1 true i)
    (kernelHandler (sig := sig) hb.2.1) ready v.selected.kernel (.refl _) (.refl _)
    (HighCert.policyBacking d.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩
    (fun st q v mem hq => (HighCert.execKeep_fit i).nmi q hq (pauseStores st q v mem))
  have plan := Resume.PlanCost.map wide
    (Q := BeforeMeta (SlotTameS i HighCert.physKeep w e sig))
    fun _ _ _ _ _ step => Selected.execCopyLog hb.1 step.1 step.2
  have carried := costCarry
    (X := fun q z _ _ => BootPair.ModelReplay w e sig q z ∧ z.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    plan ⟨v.availableFrom cut,v.selected.root⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.root.trans cur.2⟩)
  have typed := Cost.map carried (Q := ExecCopyTickS i w e sig) fun _ _ _ _ _ h => h
  apply Cost.weaken (Cost.map (Cost.history typed) (Q := ExecStackTickS i w e sig) fun _ _ _ _ _ h => .inr h)
  intro l f out
  have path := out.1.map (Q := ExecCopyTick i w e sig) fun _ _ _ _ _ s => ExecCopyTickS.old s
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

theorem ExecKernelVisit.resetLeafMeta (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (proof : ProcessOutside.Exec.Leaf.Cert cost (view d) Q)
    (preserve : ∀ {z}, Q z → Frame (ExecResetKeep i) d.cpu.external z.ram) :
    Cost e sig (ExecStackTickS i w e sig) cost t d
      (ExecResetVisit w e sig b i j a d.cpu.external Q) := by
  have plan := ProcessOutside.Exec.Leaf.follow (i := t)
    (kernelHandler (sig := sig) hb.2.1) v.selected.ready v.selected.kernel proof (.refl _)
  apply Cost.weaken (Cost.map (Cost.history plan) (Q := ExecStackTickS i w e sig) fun _ _ _ _ _ h => .inl h)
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

theorem ExecKernelVisit.finishLeafMeta (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (proof : ProcessOutside.Exec.Leaf.Cert cost (view d) Q)
    (preserve : ∀ {z y}, Q z → Matches z y →
      Frame ExecResetBase d.cpu.external y.ram ∧ ExecBreaks d.cpu.external y.ram) :
    Cost e sig (ExecLeafTick w e sig) cost t d
      (fun l f => ExecKernelVisit w e sig b i j a l f ∧ ∃ z, Q z ∧ Matches z (view f)) := by
  have plan := ProcessOutside.Exec.Leaf.follow (i := t)
    (kernelHandler (sig := sig) hb.2.1) v.selected.ready v.selected.kernel proof (.refl _)
  apply Cost.weaken (Cost.map (Cost.history plan) (Q := ExecLeafTick w e sig) fun _ _ _ _ _ h => h)
  rintro l f ⟨path,_,ready,kernel,kept,data,_,z,post,mt⟩
  obtain ⟨fr,brk⟩ := preserve post mt
  have steps := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1.1.kernel
  have sel := v.selected
  have tables : Frame BootPT.area d.cpu.external f.cpu.external :=
    fr.mono fun _ hp => .inr (.inr (.inr (.inr hp)))
  have selected : Selected w e i f :=
    ⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image tables,
      kept.root.trans sel.root,KernelChecked.memory steps sel.ready ready kept sel.memory,
      by rw [data.debugctl]; exact sel.off⟩
  have advance := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s => execLeafAdvance s hb.1
  exact ⟨v.resetAdvance hb advance selected data fr brk,z,post,mt⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
