import Kernel.Proofs.NicAdminChdirBodyStride
import Kernel.Proofs.FamilyPathsRemoveEffects
import Kernel.Proofs.FamilyPathsReturn
import Kernel.Proofs.FamilyForkSuccessTables
import Kernel.Proofs.FsRunFileFields
import Kernel.Proofs.RunGuardFreshCwd

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr field_nat field_workspace)
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables poolWords)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (BodyKeep CallerPrivateCwd CallerPrivate)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds inodeAddr_toNat fieldAddr_toNat
  inoId inoRefs inoNlink inoBlk RamfsInv blkAddr poolBase)
open Kernel.Proofs.KernelTables.RuntimeInode.Release (Scan unmark)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (chdirStoreRam chdirIncRam chdirClearRam
  chdirScanInit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {m m0 S T : Ram} {i : Fin 16} {n o words : Nat}

def ChdirStoreKeep (i : Fin 16) (n o : Nat) (q : Addr) : Prop :=
  ¬ Window (0x20d210 + 912*i.val + 724) 4 q ∧ ¬ Window ((inodeAddr n).toNat + 32) 4 q ∧
    ¬ Window ((inodeAddr o).toNat + 32) 4 q

theorem chdirStoreKeep_frame (m : Ram) (i : Fin 16) {n o : Nat} (hn : n < 256) (hoo : o < 256) :
    Frame (ChdirStoreKeep i n o) m (chdirStoreRam m i n o) := by
  have b1 := inodeAddr_bounds hn
  have b2 := inodeAddr_bounds hoo
  have f1 : (inodeAddr n + 32).toNat = (inodeAddr n).toNat + 32 :=
    fieldAddr_toNat hn (c := 32) (by decide)
  have f2 : (inodeAddr o + 32).toNat = (inodeAddr o).toNat + 32 :=
    fieldAddr_toNat hoo (c := 32) (by decide)
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  unfold chdirStoreRam chdirIncRam
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _)
    (by omega) ?_) (by omega) ?_) (by omega) ?_
  all_goals
    intro q hq lo hi
    unfold ChdirStoreKeep Window at hq
    omega

theorem chdirStoreRam_cwd (m : Ram) (i : Fin 16) (n : Nat) {o : Nat} (hoo : o < 256) :
    memLoad (chdirStoreRam m i n o) (fieldAddr i 724) 32 = BitVec.ofNat 32 n := by
  have b2 := inodeAddr_bounds hoo
  have f2 : (inodeAddr o + 32).toNat = (inodeAddr o).toNat + 32 :=
    fieldAddr_toNat hoo (c := 32) (by decide)
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  unfold chdirStoreRam
  rw [read_past _ _ _ _ _ ?_]
  all_goals first
    | (unfold Separate; omega)
    | (unfold chdirIncRam; exact read_back _ _ _ (by decide) (by decide))

theorem chdirStoreTables (rt : RuntimeTables w m) (pr : Kernel.Proofs.Direct.Present m)
    (hn : n < 256) (hoo : o < 256) : RuntimeTables w (chdirStoreRam m i n o) := by
  have fr := chdirStoreKeep_frame m i hn hoo
  have b1 := inodeAddr_toNat hn
  have b2 := inodeAddr_toNat hoo
  have f1 : (inodeAddr n + 32).toNat = (inodeAddr n).toNat + 32 :=
    fieldAddr_toNat hn (c := 32) (by decide)
  have f2 : (inodeAddr o + 32).toNat = (inodeAddr o).toNat + 32 :=
    fieldAddr_toNat hoo (c := 32) (by decide)
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  have prN : Kernel.Proofs.Direct.Present (chdirStoreRam m i n o) := by
    unfold chdirStoreRam chdirIncRam
    exact SlotModel.ProcessRun.present_store (SlotModel.ProcessRun.present_store
      (SlotModel.ProcessRun.present_store pr _ _) _ _) _ _
  have fs : RamfsInv poolWords (chdirStoreRam m i n o) := by
    unfold chdirStoreRam chdirIncRam
    exact ((rt.boot.fs.store_hdr hn _ f1 (by decide) (.inr (.inr (by decide)))).store_low _
      (by omega)).store_hdr hoo _ f2 (by decide) (.inr (.inr (by decide)))
  have key : FsRun.Protected w (chdirStoreRam m i n o) := by
    unfold chdirStoreRam chdirIncRam
    exact ((rt.boot.key.store_hdr hn _ f1 (by decide) (.inr (.inl ⟨by decide,by decide⟩))).store_low _
      (by omega)).store_hdr hoo _ f2 (by decide) (.inr (.inl ⟨by decide,by decide⟩))
  have work : FsRun.WorkIndex (chdirStoreRam m i n o) :=
    rt.boot.work.frame (fr.mono fun q hq => by
      unfold Window at hq
      unfold ChdirStoreKeep Window
      refine ⟨?_,?_,?_⟩ <;> omega)
  have pool : poolBase (chdirStoreRam m i n o) = poolBase m := by
    unfold poolBase
    apply fr.load
    refine ⟨by decide,by decide,fun q lo hi => ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold ChdirStoreKeep Window
    refine ⟨?_,?_,?_⟩ <;> omega
  have dir : FsRun.WorkDir (chdirStoreRam m i n o) :=
    rt.dir.frame (fr.mono fun q hq => by
      unfold Window at hq
      unfold ChdirStoreKeep Window
      refine ⟨?_,?_,?_⟩ <;> omega)
  obtain ⟨fds,bal,ends,_⟩ := FsRun.file_fields rt.files rt.balanced rt.ends
    (fr.mono fun q hq => by
      unfold ChdirStoreKeep Window
      rcases hq with ⟨j,h⟩ | h
      · have := j.isLt
        unfold Window at h
        refine ⟨?_,?_,?_⟩ <;> first | omega | (by_cases e : j.val = i.val <;> omega)
      · refine ⟨?_,?_,?_⟩ <;> omega) prN
  exact ⟨⟨fs,key,work,pool.trans rt.boot.pool⟩,dir,fds,bal,ends⟩

theorem chdirWalkScan (hw : words ≤ 0x40000) (hoo : o < 256) (inv : RamfsInv words m) :
    ∀ j, j ≤ 2048 → Scan words m o j m (SlotModel.FsRecovery.Inode.walk m o j) := by
  intro j hj
  induction j with
  | zero => exact chdirScanInit inv
  | succ j ih =>
    have s := ih (by omega)
    show Scan words m o (j+1) m
      (if inoBlk (SlotModel.FsRecovery.Inode.walk m o j) o j = 0
        then SlotModel.FsRecovery.Inode.walk m o j
        else memStore (unmark (SlotModel.FsRecovery.Inode.walk m o j)
          ((inoBlk (SlotModel.FsRecovery.Inode.walk m o j) o j).toNat - 1)) (blkAddr o j) 0#32)
    split
    next z => exact s.skip (by omega) z
    next z => exact s.step hw hoo (by omega) z

theorem chdirFreeChange (lo : 4 ≤ o) (hoo : o < 256) (inv : RamfsInv poolWords S) :
    Remove.Change o 0x123ff00 S
      (chdirClearRam (SlotModel.FsRecovery.Inode.walk S o 2048) o) :=
  Remove.Change.free lo hoo ⟨by decide,by decide⟩
    (chdirWalkScan (by decide) hoo inv 2048 (Nat.le_refl _)).toFreed

theorem or_one_ne (a : BitVec 32) : a ||| 1 ≠ 0 := by
  intro h
  have h2 : (a ||| 1).getLsbD 0 = (0 : BitVec 32).getLsbD 0 := by rw [h]
  have h3 : (a ||| 1).toNat = (0 : BitVec 32).toNat := by rw [h]
  first
    | (simp at h2; done)
    | (simp [BitVec.getLsbD_or,BitVec.getLsbD_ofNat] at h2; done)
    | (simp [BitVec.toNat_or] at h3; done)
    | (simp [BitVec.toNat_or] at h3; omega)

theorem chdirFreeIndex (rt : RuntimeTables w S) (nz : o ≠ 0)
    (free : inoRefs S o ||| inoNlink S o = 0) : 4 ≤ o := by
  rcases Nat.lt_or_ge o 4 with lt | ge
  · exfalso
    have : o = 1 ∨ o = 2 ∨ o = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [rt.boot.key.dir_nlink] at free
      exact or_one_ne _ free
    · rw [rt.boot.key.key_nlink] at free
      exact or_one_ne _ free
    · rw [rt.dir.nlink] at free
      exact or_one_ne _ free
  · exact ge

structure ChdirEffect (i : Fin 16) (m n : Ram) : Prop where
  keep : Frame (fun q => Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivateCwd i q) m n
  files : Frame Registry.fileBytes m n
  tables : ∀ {v : InitialWorld}, RuntimeTables v m → RuntimeTables v n
  cwd : (memLoad n (fieldAddr i 724) 32).toNat < 256

theorem ChdirEffect.store (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m0 m)
    (pr : Kernel.Proofs.Direct.Present m) (hn : n < 256) (hoo : o < 256) :
    ChdirEffect i m0 (chdirStoreRam m i n o) := by
  have eff := PathEffect.scratch fr
  have st := chdirStoreKeep_frame m i hn hoo
  have b1 := inodeAddr_toNat hn
  have b2 := inodeAddr_toNat hoo
  have := i.isLt
  refine ⟨(eff.keep.mono fun _ hq => ⟨hq.1,hq.2.1⟩).trans (st.mono fun q hq => ?_),
    eff.files.trans (st.mono fun q hq => ?_),fun rt => chdirStoreTables (eff.tables rt) pr hn hoo,?_⟩
  · have priv := hq.2.2
    have keep := hq.2.1
    unfold CallerPrivateCwd CallerPrivate Window at priv
    unfold BodyKeep BootPT.area at keep
    unfold ChdirStoreKeep Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · unfold ChdirStoreKeep Window
    rcases hq with ⟨j,h⟩ | h
    · have := j.isLt
      unfold Window at h
      refine ⟨?_,?_,?_⟩ <;> first | omega | (by_cases e : j.val = i.val <;> omega)
    · refine ⟨?_,?_,?_⟩ <;> omega
  · rw [chdirStoreRam_cwd m i n hoo,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide : (256 : Nat) < 2^32))]
    exact hn

theorem ChdirEffect.release (eff : ChdirEffect i m0 S) (ch : Remove.Change o 0x123ff00 S T)
    (hoo : o < 256) : ChdirEffect i m0 T := by
  refine ⟨eff.keep.trans (ch.effect.keep.mono fun _ hq => ⟨hq.1,hq.2.1⟩),
    eff.files.trans ch.effect.files,fun rt => ch.effect.tables (eff.tables rt),?_⟩
  have b := inodeAddr_bounds hoo
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  have same : memLoad T (fieldAddr i 724) 32 = memLoad S (fieldAddr i 724) 32 :=
    ch.frame.load ⟨by omega,by omega,fun q lo hi => by
      unfold Remove.Untouched Window
      simp only [BitVec.reduceToNat]
      omega⟩
  rw [same]
  exact eff.cwd

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
