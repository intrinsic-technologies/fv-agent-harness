import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessOutExecRestoreStores
import Kernel.Proofs.ProcessFilesBulk

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (ArgBuffer)
open ProcessOutside.Exec (BeforeMeta Cost costCarry)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant)
open Assembly.Slice (SlotTameS CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d : PlatformState} {k j t : Nat} {ip va src len ret : Addr} {o : StepObs} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecStackCopy.trackMeta (h : ExecStackCopy i va src len ret x) (hw : valid w)
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) (data : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i)
    (pres : Direct.Present x.ram) :
    ∃ n, HighCert.FileTrack (fun _ => True) w (i ≠ 0) HighCert.execKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (n+1) x (ExecCopyResult i va src len ret x) := by
  obtain ⟨n,run⟩ :=
    StackCopy.UserCopy.Bulk.fileOut (P := fun _ => True) hw x.ram i va len
  have area := execBufferLow buf tree backed pres
  have addr : Direct.UserCopy.Bulk.user (!true) x = src := h.source
  refine ⟨n,run (h.slotRequest low data) ?_ ?_ id ?_ ?_ ?_ ?_ (fun _ _ => area.offKey hw) ?_ trivial⟩
  · intro _ _
    rw [addr]
    exact area.buffers (fun _ => False) true
  · intro _ _ a v log
    obtain ⟨_,_,mapped,_⟩ := log
    exact ⟨rfl,Kernel.Spec.PageTable.userByteAddress_in_slot mapped⟩
  · intro _ j hj hit
    have := (execBufferByte buf hj).2
    have := (UserState.slot_high (s := 0) hit).1
    omega
  · exact (HighCert.execKeep_fit i).stack
  · intro q hq
    have := HighCert.execKeep_tight hq; omega
  · intro j hj
    have bd := execBufferByte buf hj
    rintro (kept | hMetadata)
    · exact execBufferFree bd.1 bd.2 kept
    unfold Direct.FsRun.Metadata Window at hMetadata
    omega
  · rw [h.source]
    have := buf.2
    unfold StackCopy.RxOutAt enaRxBufBase enaDmaBase
    omega

theorem ExecKernelVisit.copyPlanMeta (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Cost e sig (ExecCopyTickS i w e sig) cost t d (fun _ f =>
      HighCert.KernelResult (fun _ => False) w e d (ExecCopyResult i va src len ret (view d)) f) := by
  obtain ⟨n,run⟩ := call.trackMeta (w := w) hb.1 low buf v.resources.io.data (v.selected.image.slots i)
    (v.resources.io.slots i) v.selected.ready.present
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
  refine ⟨n+1,by omega,Cost.weaken (Cost.map carried (Q := ExecCopyTickS i w e sig)
    fun _ _ _ _ _ h => h) ?_⟩
  exact fun out => out.1.2

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
