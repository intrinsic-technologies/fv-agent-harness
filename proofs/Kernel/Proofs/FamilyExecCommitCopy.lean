import Kernel.Proofs.FamilyExecCommitString
import Kernel.Proofs.SlotCopyOutEntry
import Kernel.Proofs.NicAdminMacFollowRxCheck
import Kernel.Proofs.UserCopyRunLowPolicy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (ArgBuffer)
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx costCarry)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d : PlatformState} {k j t : Nat} {ip p va src len ret : Addr} {o : StepObs}
  {x : View} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecStackCopy.slotRequest (h : ExecStackCopy i va src len ret x)
    (low : ret.toNat < 2^30) (data : Direct.UserMap.LayoutWords x.ram) :
    UserCopy.Bulk.Request x.ram true i va len 0x123fe00 ret x := by
  have req := h.request low data
  refine ⟨⟨req.pc,req.sp,?_,req.fetch,low⟩,req.procArg,req.start,req.size,data,.refl _,
    req.lo,req.hi⟩
  refine ⟨by decide,by decide,fun q lo hi => ?_⟩
  simp only [BitVec.reduceToNat] at lo hi
  unfold SlotModel.Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execBufferLow (buf : ArgBuffer src len) (tree : UserState.Tree m i)
    (backed : UserRun.SlotBacked m i) (pres : Direct.Present m) :
    UserCopy.Bulk.Low i src len 0x123fe00 m := by
  obtain ⟨lo,hi⟩ := buf
  refine UserCopy.Bulk.Low.ofPresent tree backed ⟨by omega,by omega,?_⟩ (by omega) ?_ pres
  · intro q a b
    unfold SlotModel.Workspace
    omega
  · change 0x123fdf0 + 96 ≤ 2^64 ∧ src.toNat + len.toNat ≤ 2^64 ∧
      (0x123fdf0 + 96 ≤ src.toNat ∨ src.toNat + len.toNat ≤ 0x123fdf0)
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execBufferByte (buf : ArgBuffer src len) (hj : j < len.toNat) :
    0x210b20 ≤ (src + bump j).toNat ∧ (src + bump j).toNat < 0x211d60 := by
  obtain ⟨lo,hi⟩ := buf
  unfold bump
  rw [addr_sum _ _ (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execBufferFree (lo : 0x210b20 ≤ p.toNat) (hi : p.toNat < 0x211d60) :
    ¬ HighCert.physKeep p := by
  intro keep
  rcases keep with (((role | files) | pass) | filter) | mac | flag
  · have := Registry.role_below role; omega
  · rcases files with ⟨u,h⟩ | h
    · unfold Window at h; omega
    · omega
  · rcases Registry.PC.MapJournal.extra_bounds (.inl pass) with h|h|⟨u,h⟩|h|h|h <;> omega
  · unfold Window at filter; omega
  · unfold Window at mac; omega
  · unfold Window at flag; omega

abbrev ExecCopyResult (i : Fin 16) (va src len ret : Addr) (x : View) :=
  Direct.UserCopy.Bulk.Result true i va src len 0x123fe00 ret x

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecStackCopy.track (h : ExecStackCopy i va src len ret x) (hw : valid w)
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) (data : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i)
    (pres : Direct.Present x.ram) :
    ∃ n, HighCert.ATrackC w (i ≠ 0) HighCert.physKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (n+1) x (ExecCopyResult i va src len ret x) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyOutEntry hw x.ram i va len
  have area := execBufferLow buf tree backed pres
  have addr : Direct.UserCopy.Bulk.user (!true) x = src := h.source
  refine ⟨n,HighCert.ATrackC.journal_outside ?_⟩
  refine run (h.slotRequest low data) ?_ ?_ id ?_ ?_ ?_ ?_ (fun _ _ => area.offKey hw) ?_
  · intro _ _
    rw [addr]
    exact area.buffers (fun _ => False) true
  · intro _ _
    exact area.journal fun _ _ _ hit => ⟨rfl,hit⟩
  · intro _ j hj hit
    have := (execBufferByte buf hj).2
    have := (UserState.slot_high (UserRun.private_slot hit)).1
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

abbrev ExecCopyTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  WithRx (ExecPhysElf i w e sig)

theorem ExecCopyTick.strong (h : ExecCopyTick i w e sig k c d o) (b : PlatformState) :
    StrongTick w e sig b k c d o := h.1.tame.strong b

theorem ExecKernelVisit.copyPlan (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecCopyTick i w e sig) cost t d (fun _ f =>
      HighCert.KernelResult (fun _ => False) w e d (ExecCopyResult i va src len ret (view d)) f) := by
  obtain ⟨n,run⟩ := call.track (w := w) hb.1 low buf v.resources.io.data (v.selected.image.slots i)
    (v.resources.io.slots i) v.selected.ready.present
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
  refine ⟨n+1,by omega,(carried.map (Q := ExecCopyTick i w e sig)
    fun _ _ _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩).weaken ?_⟩
  exact fun out => out.1.2

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
