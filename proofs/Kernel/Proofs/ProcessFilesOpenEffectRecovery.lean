import Kernel.Proofs.ProcessFilesOpenEffectAllocation
import Kernel.Proofs.ProcessFilesOpenEffectTail
import Kernel.Proofs.ProcessFilesReadValue

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Open
open SlotModel.FsRun.SysOpen (AtSplit OpenResolved OpenCleared splitStores frameOfWrites openWrites)
open SlotModel.FsRun.SysOpen.Effect (Creation)
open SlotModel.FsRun.FamilyFiles (Scratch)
open SlotModel.SysSeek (ReadByte)
open SlotModel.FsRecovery.Close (ObjectArea)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {z y u v : View} {p : Fin 16} {i count : Nat} {rs : Direct.ProcessRun.Regs}
  {c : PlatformState}

theorem readRecords {q : Addr} (hp : ReadByte q) : FsRun.Records q := by
  rcases hp with tab | row
  · exact tab.records
  exact ⟨by omega,by omega⟩

theorem readScratch {q : Addr} (hp : ReadByte q) : ¬ Scratch q := by
  have loc := readRecords hp
  unfold FsRun.Records at loc
  unfold Scratch Window
  omega

theorem resolveReads (res : OpenResolved rs m z) : Frame ReadByte m z.ram :=
  res.frame.mono fun _ hp => ⟨hp.input,readScratch hp⟩

theorem splitReads (hs : AtSplit rs p z y) : Frame ReadByte z.ram y.ram := by
  refine (splitStores hs).mono ?_
  intro q hp hit
  have := readRecords hp
  unfold FsRun.Records at this
  unfold Window at hit
  omega

theorem fullReads (hi : i < 256) (af : Mode.After u i none v) :
    Frame ReadByte u.ram v.ram := by
  refine frameOfWrites (af.frame hi) ?_
  intro q hp r hr
  have := readRecords hp
  unfold FsRun.Records at this
  simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> dsimp only <;> omega

theorem creationObjects (made : Creation p i y u) : Frame ObjectArea y.ram u.ram := by
  obtain ⟨_,_,_,_,_,_,_,_,_,before,cl,names,_,ram⟩ := made.allocation
  have hi := made.bound
  have := inodeAddr_bounds hi
  rw [ram]
  refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  · refine (before.mono ?_).trans ((cl.frame.mono ?_).trans ((openWrites hi names).mono ?_))
    · intro q hq hit
      unfold ObjectArea at hq
      unfold Window at hit
      omega
    · intro q hq
      unfold ObjectArea at hq
      exact ⟨FsRun.Records.input ⟨by omega,by omega⟩,by unfold Window; omega,
        by unfold Window; omega⟩
    · intro q hq
      unfold ObjectArea at hq
      unfold SlotModel.FsRun.Paths.mkdirUntouched Window
      omega
  · intro q hq lo high
    simp only [BitVec.reduceToNat] at lo high
    unfold ObjectArea at hq
    omega

theorem rollbackObjects (hi : i < 256) (h : Mode.Failed rs u count i v) :
    Frame ObjectArea u.ram v.ram := by
  obtain ⟨a,b,af,roll,ret⟩ := h
  rw [ret.ram]
  refine Frame.trans (frameOfWrites (af.frame hi) ?_) (frameOfWrites (roll.frame hi) ?_)
  · intro q hq r hr
    unfold ObjectArea at hq
    simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only <;> omega
  intro q hq r hr
  have := (Rollback.range hi r hr).1
  unfold ObjectArea at hq
  exact .inl (by omega)

theorem rollbackLive (hi : i < 256) (h : Mode.Failed rs u count i v)
    (vm : Matches v (view c)) (live : inoId c.cpu.external i ≠ 0) :
    inoMode c.cpu.external i = inoMode u.ram i ∧ inoNlink c.cpu.external i = 0 := by
  obtain ⟨a,b,af,roll,ret⟩ := h
  have first := exhausted hi af i hi
  have last : Fields b.ram c.cpu.external i := by rw [← ret.ram]; exact actual vm i hi
  have busy : inoId b.ram i ≠ 0 := fun zero => live (last.id.symm.trans zero)
  have keep := join (Survive.release roll.effects hi Ofile.stack roll.ram i hi (.inr busy)) last
  have md : inoMode (Rollback.entry a.ram i) i = inoMode c.cpu.external i := keep 16 32 (by decide)
  have orig : inoMode u.ram i = inoMode a.ram i := first 16 32 (by decide)
  have := inodeAddr_bounds hi
  have := Rollback.links hi
  have stack : (0x123fec8 : Addr).toNat = 0x123fec8 := rfl
  have addr : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  rw [← md,orig,← keep.links]
  unfold inoMode inoNlink Rollback.entry pushed Rollback.unlinked
  constructor
  · rw [read_past _ _ _ _ _ (by unfold Separate; omega),
      read_past _ _ _ _ _ (by unfold Separate; omega)]
  rw [read_past _ _ _ _ _ (by unfold Separate; omega),read_back _ _ _ (by decide) (by decide)]
  rfl

end Kernel.Proofs.Direct.ProcessFiles.OpenResult
