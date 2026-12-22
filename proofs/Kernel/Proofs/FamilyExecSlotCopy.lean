import Kernel.Proofs.FamilyExecCommitCopy
import Kernel.Proofs.NicAdminMacCopySEntry
import Kernel.Proofs.FamilyExecSlotVisit
import Kernel.Proofs.FamilyExecCommitInput

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (ArgBuffer)
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx costCarry)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant)
open Assembly.Slice (SlotTameS CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d : PlatformState} {k j t : Nat} {ip va src len ret : Addr} {o : StepObs} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecStackCopy.trackS (h : ExecStackCopy i va src len ret x) (hw : valid w)
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) (data : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i)
    (pres : Direct.Present x.ram) :
    ∃ n, HighCert.ATrackS w (i ≠ 0) HighCert.physKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (n+1) x (ExecCopyResult i va src len ret x) := by
  obtain ⟨n,run⟩ :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry hw x.ram i va len
  have area := execBufferLow buf tree backed pres
  have addr : Direct.UserCopy.Bulk.user (!true) x = src := h.source
  refine ⟨n,run (h.slotRequest low data) ?_ ?_ id ?_ ?_ ?_ ?_ (fun _ _ => area.offKey hw) ?_⟩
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
  · intro q hq stack
    exact (Nat.not_le_of_gt (HighCert.physKeep_low hq)) stack.1
  · intro q hq
    have := HighCert.physKeep_low hq; omega
  · intro j hj
    have bd := execBufferByte buf hj
    exact execBufferFree bd.1 bd.2
  · rw [h.source]
    have := buf.2
    unfold StackCopy.RxOutAt enaRxBufBase enaDmaBase
    omega

def ExecCopyTickS (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k c d o => SlotTameS i HighCert.physKeep w e sig k c d o ∧
  BootPair.ModelReplay w e sig k c ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 i

theorem ExecCopyTickS.old (h : ExecCopyTickS i w e sig k c d o) : ExecCopyTick i w e sig k c d o :=
  ⟨⟨h.1.old,h.2.1,h.2.2⟩,h.1.2⟩

theorem ExecCopyTickS.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ExecCopyTickS i w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) (other : i ≠ 0) :
    PassiveEffects VisitInvariant w e sig b k :=
  slotVisitEffects hb edge hit.1 other hit.2.1 hit.2.2

theorem ExecKernelVisit.historyFrom (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitInput w e sig b k i ip j a) :
    ∃ q y cost, Assembly.Here w e sig b q y ∧ 0 < cost ∧
      Span e sig (CheckedTick w e sig b) q y t d ∧ q + cost ≤ t := by
  obtain ⟨q,y,cost,here,pos,path,lo⟩ := cut.history
  have le := v.checked.fold (fun u _ => j ≤ u) (Nat.le_refl _)
    fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev
  exact ⟨q,y,cost,here,pos,path.trans v.checked,Nat.le_trans lo le⟩

theorem ExecKernelVisit.availableFrom (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitInput w e sig b k i ip j a) : restricted w d.cpu.external := by
  obtain ⟨_,_,_,here,_,path,_⟩ := v.historyFrom cut
  exact ticks_restricted path
    ((boot_restricted here.boot).frame (here.intact.frame.mono fun _ hp => .inr (.inr hp)))

theorem ExecKernelVisit.copyPlanS (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecCopyTickS i w e sig) cost t d (fun _ f =>
      HighCert.KernelResult (fun _ => False) w e d (ExecCopyResult i va src len ret (view d)) f) := by
  obtain ⟨n,run⟩ := call.trackS (w := w) hb.1 low buf v.resources.io.data (v.selected.image.slots i)
    (v.resources.io.slots i) v.selected.ready.present
  have ready := HighCert.Ready.ofImage v.selected.ready v.selected.image v.resources.dma
  have plan := HighCert.ATrackS.follow (i := t) run (UserCopy.Bulk.slotStores.protects hb.1 true i)
    (kernelHandler (sig := sig) hb.2.1) ready v.selected.kernel (.refl _) (.refl _)
    (HighCert.policyBacking d.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun pause => Selected.physPauseAvoid pause)
  have carried := costCarry
    (X := fun q z _ _ => BootPair.ModelReplay w e sig q z ∧ z.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    plan ⟨v.availableFrom cut,v.selected.root⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.root.trans cur.2⟩)
  refine ⟨n+1,by omega,(carried.map (Q := ExecCopyTickS i w e sig)
    fun _ _ _ _ _ h => h).weaken ?_⟩
  exact fun out => out.1.2

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
