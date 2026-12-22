import Kernel.Proofs.ProcessFileRegularCountUnlink
import Kernel.Proofs.ProcessFilesRenameRow
import Kernel.Proofs.ProcessFilesRenameName

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (load_apart store_frame)
open SlotModel.FsRun.Rename (parentRam callFrame)
open SlotModel.FsRun.Rename.Trace (Accepted Released NameStores Unchanged)
open SlotModel.FsRun.Paths (nameOutside)
open SlotModel.FsRun.Paths.Remove (detached)
open SlotModel.FsRecovery.Close (ObjectArea same_file)
open ProcessFilePool.Accounting (Same stateLow cwdLow afterPut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m n : Ram} {o t d : Nat}

private theorem unchangedBoth (step : Unchanged m n) (old : both m) : both n := by
  rcases step with rfl | rfl
  · exact old
  refine readBoth ((callFrame m).mono ?_) old
  intro p hp
  unfold FsRun.Records at hp
  unfold Window
  omega

private theorem replaceBoth (step : Released m t n) (old : both m) : both n := by
  obtain ⟨lo,hi,r,fr,ch,eff,out⟩ := step
  have prior := unchangedBoth fr old
  have room : SlotModel.FsRun.Paths.Remove.Room 0x123fed8 := ⟨by decide,by decide⟩
  let pushed := memStore (detached r t) 0x123fed8 (0x204cd7#64)
  have clear : vacant pushed := by
    intro u high empty
    have := inodeAddr_bounds u.isLt
    refine viaPrefix u ?_ (detachVacant hi prior.2) high empty
    unfold pushed
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hit low upper
    unfold prefixBytes Window at hit
    simp only [BitVec.reduceToNat] at low upper
    omega
  refine ⟨releaseChange lo hi room ch prior.1 ?_,afterInodePut hi room.stack eff out clear⟩
  have link : Same r (detached r t) t := by
    have := inodeAddr_bounds hi
    have off : (inodeAddr t + 32).toNat = (inodeAddr t).toNat + 32 :=
      fieldAddr_toNat hi (c := 32) (by decide)
    have : (inodeAddr t + 24).toNat = (inodeAddr t).toNat + 24 :=
      fieldAddr_toNat hi (c := 24) (by decide)
    unfold Same inoRefs inoId detached
    constructor <;> exact load_apart _ (by omega) (by omega) (by omega)
  have before : Same r pushed t :=
    link.trans (Same.off hi (store_frame _ 0x123fed8 0x204cd7#64 (by decide)) (.inr (by decide)))
  obtain ⟨refs,ids⟩ := afterPut hi hi room.stack eff out
  have sameRef := refs.trans before.1
  intro ok
  refine ⟨sameRef,(ids ?_).trans before.2⟩
  rcases ok with live | held
  · exact .inr (.inr (.inr live))
  exact .inr (.inr (.inl (fun z => held (sameRef.symm.trans z))))

private theorem moveBoth (ho : o < 256) (stores : NameStores o (parentRam m o d) 0 n)
    (old : both m) : both n := by
  have base := inodeAddr_toNat ho
  have addr := fieldAddr_toNat ho (c := 24) (by decide)
  have fr : Frame (fun p => ¬ Window ((inodeAddr o).toNat + 24) 4 p ∧ nameOutside o p) m n := by
    refine Frame.trans (m' := parentRam m o d) ?_ ((stores.frame ho).mono fun _ hp => hp.2)
    unfold parentRam
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro p hp lo hi
    exact hp.1 ⟨by omega,by omega⟩
  have low : Frame (fun p => p.toNat < 0x211d60) m n :=
    fr.mono fun p hp => by unfold nameOutside Window; omega
  have files : Frame ObjectArea m n := by
    refine fr.mono ?_
    intro p hp
    unfold ObjectArea at hp
    unfold nameOutside Window
    omega
  have prefixFr (j : Nat) (hj : j < 256) :
      Frame (Window (inodeAddr j).toNat 20) m n := by
    refine fr.mono ?_
    intro p hp
    have := inodeAddr_toNat hj
    unfold Window at hp
    unfold nameOutside Window
    by_cases h : o < j <;> omega
  refine ⟨kept old.1 ?_ ?_ ?_ ?_,?_⟩
  · intro j hj
    have := inodeAddr_bounds hj
    unfold inoId
    apply (prefixFr j hj).load
    exact ⟨by omega,by omega,fun _ a b => ⟨a,by omega⟩⟩
  · intro j hj
    have := inodeAddr_toNat hj
    have off : (inodeAddr j + 32).toNat = (inodeAddr j).toNat + 32 :=
      fieldAddr_toNat hj (c := 32) (by decide)
    unfold inoRefs
    apply fr.load
    refine ⟨by omega,by omega,?_⟩
    intro p a b
    unfold nameOutside Window
    by_cases h : o < j <;> omega
  · refine sameDescriptions ?_
    intro k
    rw [same_file files k]
    exact ⟨Iff.rfl,rfl,rfl⟩
  · refine sameDirs ?_ (cwdLow low)
    intro v
    unfold active SlotModel.Schedule.stateWord
    rw [stateLow low v]
  intro u high empty
  exact viaPrefix u (prefixFr u.val u.isLt) old.2 high empty

private theorem acceptedBoth {i : Fin 16} (ok : Accepted i m n) (old : both m) : both n := by
  obtain ⟨_,hi,_,_,_,_,_,same | moved⟩ := ok
  · rw [same.2]
    exact old
  obtain ⟨r,prep,stores⟩ := moved.2.2
  refine moveBoth hi stores ?_
  rcases prep with ⟨_,rfl⟩ | release
  · exact old
  exact replaceBoth release old

variable [Kernel.Proofs.NetworkConfig]

theorem renameBoth : AtResult both RenameAt := by
  intro w e sig b j i n ip t c _ _ out old
  obtain ⟨_,_,_,_,h,arr,_,_,_,_,_,_,_,_,q,_,first,rel,result⟩ := out
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,mt⟩ := arr
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  have prior := replyBoth before old
  refine readBoth (m := q.ram) (rel.mem.mono fun _ hp => hp.input) ?_
  rcases result with failed | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,second,ret⟩
  · rcases failed.2 with err | ok
    · exact unchangedBoth err.2 (readBoth (mkdirRecords first.frame) prior)
    exact ok.2.elim
  have resolved := readBoth (mkdirRecords second.frame) prior
  rcases ret.2 with err | ⟨_,_,accepted⟩
  · exact unchangedBoth err.2 resolved
  exact acceptedBoth accepted resolved

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
