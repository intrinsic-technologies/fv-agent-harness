import Kernel.Proofs.ProcessFileRegularCountFrame
import Kernel.Proofs.ProcessFilePoolDirectory
import Kernel.Proofs.NicAdminChdirBodyGrant
import Kernel.Proofs.ProcessFilesDomainRmdir

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun (chdirStoreRam chdirIncRam chdirStoreRam_refs cwd chdirClearRam)
open SlotModel.FsRun.Paths (chdirStoreKeep_frame chdirStoreRam_cwd ChdirStoreKeep)
open SlotModel.FsRun.Paths.Remove (Change Untouched putRam)
open SlotModel.FsRun.Paths.Remove (detached)
open SlotModel.FsRecovery.Close (ObjectArea same_file)
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame load_apart)
open ProcessFilePool.Accounting (Same stateLow cwdLow afterPut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

private theorem refsAddr {u : Nat} (bound : u < 256) :
    (inodeAddr u + 32).toNat = (inodeAddr u).toNat + 32 :=
  fieldAddr_toNat bound (c := 32) (by decide)

theorem swap {m : Ram} {n o : Nat} {i : Fin 16} (hn : n < 256) (ho : o < 256)
    (live : active m i) (was : (cwd m i).toNat = o)
    (valid : 4 ≤ n → inoId m n ≠ 0) (old : account m) :
    account (chdirStoreRam m i n o) := by
  let r := chdirStoreRam m i n o
  have fr : Frame (ChdirStoreKeep i n o) m r := chdirStoreKeep_frame m i hn ho
  have bn := inodeAddr_toNat hn
  have bo := inodeAddr_toNat ho
  have off := field_nat i (off := 724) (by decide)
  have files : Frame ObjectArea m r := by
    apply fr.mono
    intro p hp
    unfold ObjectArea at hp
    unfold ChdirStoreKeep Window
    omega
  have ids (u : Inode) : inoId r u.val = inoId m u.val := by
    unfold inoId
    apply fr.load
    unfold Inside
    rw [inodeAddr_toNat u.isLt]
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold ChdirStoreKeep Window
    by_cases a : u.val ≤ n <;> by_cases b : u.val ≤ o <;> omega
  have states (v : Fin 16) :
      SlotModel.Schedule.stateWord r v = SlotModel.Schedule.stateWord m v := by
    unfold SlotModel.Schedule.stateWord
    apply fr.load
    unfold Inside
    rw [field_nat v (by decide)]
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold ChdirStoreKeep Window
    by_cases a : v.val ≤ i.val <;> omega
  have diff (u : Inode) :
      count r u + (if u.val = o then 1 else 0) =
      count m u + (if u.val = n then 1 else 0) := by
    have rows := sameDescriptions (m := m) (r := r) (fun k => by
      rw [same_file files k]; exact ⟨Iff.rfl,rfl,rfl⟩) u
    have e := exchange (dir m u) (dir r u) i (by
      intro v ne
      have eq : cwd r v = cwd m v := by
        have diff : v.val ≠ i.val := fun h => ne (Fin.ext h)
        unfold cwd
        apply fr.load
        unfold Inside
        rw [field_nat v (by decide)]
        refine ⟨by omega,by omega,?_⟩
        intro p lo hi
        unfold ChdirStoreKeep Window
        by_cases a : v.val ≤ i.val <;> omega
      unfold dir
      rw [states v,eq])
    have now : (cwd r i).toNat = n := by
      change (memLoad (chdirStoreRam m i n o) (fieldAddr i 724) 32).toNat = _
      rw [chdirStoreRam_cwd m i n ho,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold active at live
    have left : dir m u i = if u.val = o then 1 else 0 := by
      unfold dir
      rw [was]
      simp only [live,true_and,show o = u.val ↔ u.val = o from eq_comm]
    have right : dir r u i = if u.val = n then 1 else 0 := by
      unfold dir
      rw [states i,now]
      simp only [live,true_and,show n = u.val ↔ u.val = n from eq_comm]
    rw [left,right] at e
    unfold count
    rw [rows]
    omega
  have newRefs (u : Inode) :
      inoRefs (chdirIncRam m i n) u.val =
        inoRefs m u.val + (if u.val = n then 1 else 0) := by
    have atU := refsAddr u.isLt
    have atN := refsAddr hn
    have bu := inodeAddr_toNat u.isLt
    unfold chdirIncRam inoRefs
    rw [read_past _ (fieldAddr i 724) (BitVec.ofNat 32 n) (inodeAddr u.val + 32) 32
      (by unfold Separate; omega)]
    by_cases eq : u.val = n
    · rw [ite_eq_left eq,eq]
      exact read_back _ _ _ (by decide) (by decide)
    rw [ite_eq_right eq]
    refine Eq.trans ?_ (BitVec.add_zero _).symm
    exact read_past _ _ _ _ _ (by unfold Separate; by_cases a : u.val ≤ n <;> omega)
  have changeRefs (u : Inode) :
      inoRefs r u.val + (if u.val = o then 1 else 0) =
      inoRefs m u.val + (if u.val = n then 1 else 0) := by
    rw [← newRefs u]
    by_cases eq : u.val = o
    · rw [ite_eq_left eq,eq]
      unfold r
      rw [chdirStoreRam_refs,BitVec.sub_add_cancel]
    rw [ite_eq_right eq]
    refine (BitVec.add_zero _).trans ?_
    have atU := refsAddr u.isLt
    have atO := refsAddr ho
    have bu := inodeAddr_toNat u.isLt
    unfold r inoRefs chdirStoreRam
    exact read_past _ _ _ _ _ (by unfold Separate; by_cases a : u.val ≤ o <;> omega)
  change account r
  refine ⟨fun zero => old.1 ((ids 0).symm.trans zero),?_⟩
  intro u hi
  rw [ids u]
  have eq := diff u
  constructor
  · intro used
    have balance := (old.2 u hi).1 used
    have result := changeRefs u
    have words := congrArg (BitVec.ofNat 32) eq
    rw [BitVec.ofNat_add,BitVec.ofNat_add,← balance] at words
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at words
    have ref : inoRefs r u.val = BitVec.ofNat 32 (count r u) := by
      have eqO : BitVec.ofNat 32 (if u.val = o then 1 else 0) =
          (if u.val = o then (1 : BitVec 32) else 0) := by split <;> rfl
      have eqN : BitVec.ofNat 32 (if u.val = n then 1 else 0) =
          (if u.val = n then (1 : BitVec 32) else 0) := by split <;> rfl
      rw [eqO,eqN] at words
      have e := congrArg (fun a : BitVec 32 => a - (if u.val = o then 1 else 0))
        (result.trans words.symm)
      simpa only [BitVec.add_sub_cancel] using e
    rw [ref,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := bound r u; omega)]
  · intro positive
    by_cases eqn : u.val = n
    · rw [eqn]; exact valid (by omega)
    apply (old.2 u hi).2
    rw [ite_eq_right eqn] at eq
    omega

theorem releaseChange {m n : Ram} {j : Nat} {s : Addr} (lo : 4 ≤ j) (hi : j < 256)
    (room : SlotModel.FsRun.Paths.Remove.Room s) (change : Change j s m n)
    (old : account m) (same : inoId n j ≠ 0 ∨ inoRefs m j ≠ 0 → Same m n j) :
    account n := by
  unfold SlotModel.FsRun.Paths.Remove.Room at room
  have base := inodeAddr_bounds hi
  have low : Frame (fun p => p.toNat < 0x211d60) m n := by
    apply change.frame.mono
    intro p hp
    unfold Untouched Window
    omega
  have files : Frame ObjectArea m n := by
    apply change.frame.mono
    intro p hp
    unfold ObjectArea at hp
    unfold Untouched Window
    omega
  have countEq (u : Inode) : count n u = count m u := by
    have rows := sameDescriptions (m := m) (r := n) (fun k => by
      rw [same_file files k]
      exact ⟨Iff.rfl,rfl,rfl⟩) u
    have dirs := sameDirs (m := m) (r := n) (fun v => by
      unfold active SlotModel.Schedule.stateWord
      rw [stateLow low v]) (cwdLow low) u
    unfold count
    rw [rows,dirs]
  have other (k : Nat) (hk : k < 256) (ne : j ≠ k) : Same m n k := by
    have := inodeAddr_bounds hk
    have := inodeAddr_apart hi hk ne
    refine Same.slot hk (change.frame.mono ?_)
    intro p hp
    unfold Untouched Window
    unfold Window at hp
    omega
  refine ⟨fun z => old.1 ((other 0 (by decide) (by omega)).2.symm.trans z),?_⟩
  intro u high
  rw [countEq u]
  obtain ⟨balance,live⟩ := old.2 u high
  have preserved (ok : inoId n u.val ≠ 0 ∨ inoRefs m u.val ≠ 0) : Same m n u.val := by
    by_cases eq : j = u.val
    · rw [← eq] at ok ⊢
      exact same ok
    exact other _ u.isLt eq
  constructor
  · intro used
    obtain ⟨refs,id⟩ := preserved (.inl used)
    rw [refs]
    exact balance (fun z => used (id.trans z))
  intro held
  have was := live held
  have nz : inoRefs m u.val ≠ 0 := by
    intro z
    have h := balance was
    rw [z] at h
    change 0 = count m u at h
    omega
  rw [(preserved (.inr nz)).2]
  exact was

theorem dropCleared {m : Ram} {o : Nat} (lo : 4 ≤ o) (hi : o < 256)
    (fs : RamfsInv FsRun.poolWords m) (_ : inoId m o ≠ 0)
    (zero : inoRefs m o ||| inoNlink m o = 0) (old : account m) :
    account (chdirClearRam (SlotModel.FsRecovery.Inode.walk m o 2048) o) := by
  have zeroLeft (x y : BitVec 32) (h : x ||| y = 0) : x = 0 := by bv_kernel
  have noRefs := zeroLeft _ _ zero
  refine releaseChange (s := 0x123ff00) lo hi ⟨by decide,by decide⟩
    (SlotModel.FsRun.Paths.chdirFreeChange lo hi fs) old ?_
  rintro (used | refs)
  · exact (used (clearGeneration hi _)).elim
  exact (refs noRefs).elim

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
