import Kernel.Proofs.ProcessFileBytesBody

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.ProcessFileBytes (Point Inodes FileData)
open _root_.Kernel.Proofs.Direct.ProcessFiles.WriteLeaf (Owned sample)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

inductive Prediction (i : Nat) (m : Ram) (off len : Addr) : Nat → Addr → Prop
  | empty (zero : len = 0) : Prediction i m off len (firstCost off len) 0
  | large (nz : len ≠ 0) (over : 0x800000 < off.toNat + len.toNat) :
      Prediction i m off len (firstCost off len) noSpace
  | run {r : Ram} {k n : Nat} (nz : len ≠ 0) (room : off.toNat + len.toNat ≤ 0x800000)
      (path : Rounds i off len m 0 r k n) (fit : k ≤ len.toNat) :
      Prediction i m off len (firstCost off len + (gapCost m off i + (13+(n+endCost r i off k))))
        (endValue k)

variable {x : View} {s off len v : Addr} {i k n p : Nat} {m : Ram}
    {w : InitialWorld} {C : Prop} {K : Addr → Prop} {u : ProcessView.Files.Inode}

theorem predict (i : Nat) (m : Ram) (off len : Addr) (bound : len.toNat ≤ 4096) :
    ∃ n v, 0 < n ∧ CountOrFull v ∧ Prediction i m off len n v := by
  have pos := firstPositive off len
  by_cases empty : len = 0
  · exact ⟨_,0,pos,.inl (by decide),.empty empty⟩
  by_cases large : 0x800000 < off.toNat + len.toNat
  · exact ⟨_,noSpace,pos,.inr rfl,.large empty large⟩
  obtain ⟨r,k,n,fit,path⟩ := rounds i off len m 0 (Nat.zero_le _)
  have count : CountOrFull (endValue k) := by
    unfold endValue
    split
    · exact .inr rfl
    left
    rw [bump,addr_nat (by omega)]
    omega
  exact ⟨firstCost off len + (gapCost m off i + (13+(n+endCost r i off k))),
    endValue k,by omega,count,.run empty (Nat.le_of_not_lt large) path fit⟩

theorem predictionTrack (hw : valid w) (safe : Away w K)
    (plan : Prediction i m off len n v) (h : Start w s i m off len x) :
    Track w C K n x (Recorded w x s i m v) := by
  have first := h.checkExact (C := C) safe
  cases plan with
  | empty zero => rw [ite_eq_left zero] at first; exact first
  | large nz over => rw [ite_eq_right nz,ite_eq_left over] at first; exact first
  | run nz room path fit =>
    rw [ite_eq_right nz,ite_eq_right (Nat.not_lt_of_ge room)] at first
    exact first.bind fun _ lim => withinExact hw safe h lim room path fit

private theorem savedData (x : View) (st : Stack s) :
    Frame FileData x.ram (saved s x) := by
  apply (saved_frame x st).mono
  intro q h win
  apply FileData.stack q h
  have := st.lo
  have := st.hi
  unfold Window at win
  unfold KStack
  omega

private theorem endMiss (fit : k ≤ len.toNat) (bound : len.toNat ≤ 4096)
    (miss : ¬ (u.val = i ∧ 0 < (endValue k).toInt ∧ off.toNat ≤ p ∧
      p < off.toNat+(endValue k).toNat)) :
    ¬ (u.val = i ∧ off.toNat ≤ p ∧ p < off.toNat+k) := by
  rintro ⟨same,lo,hi⟩
  have nat : (bump k).toNat = k := addr_nat (by omega)
  have nz : bump k ≠ 0 := by
    intro zero
    rw [zero] at nat
    change 0 = k at nat
    omega
  have pos : 0 < (bump k).toInt := by
    rw [BitVec.toInt_eq_toNat_cond,nat]
    split <;> omega
  rw [endValue,ite_eq_right nz,nat] at miss
  exact miss ⟨same,pos,lo,hi⟩

theorem Prediction.observe (plan : Prediction i m off len n v)
    (hw : valid w) (safe : Away w K) (h : Start w s i m off len x)
    (own : Owned m) (fs : RamfsInv poolWords m) (live : p < (inoSize m u.val).toNat)
    (miss : ¬ (u.val = i ∧ 0 < v.toInt ∧ off.toNat ≤ p ∧ p < off.toNat+v.toNat)) :
    ByteTrack w C K (Point u p (inoId m u.val) (sample m x.ram u.val p)) n x
      (fun z => Recorded w x s i m v z ∧ Point u p (inoId m u.val) (sample m x.ram u.val p) z.ram) := by
  have src := Point.ofSample (u := u) fs (h.model.mono Inodes.metadata) live
  have entry := Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.entry h.stack h.pc h.sp h.fetch
  have eq : entryCost x = firstCost off len := by
    unfold entryCost firstCost
    rw [h.pos,h.length]
  rw [eq] at entry
  unfold ColdGuardWrite.Entry at entry
  rw [h.pos,h.length] at entry
  have first := ByteTrack.fromPoint (C := C) safe src entry
  cases plan with
  | empty zero =>
    rw [ite_eq_left zero] at first
    refine first.weaken fun y ret => ⟨h.skipped (.inl ⟨rfl,zero⟩) ret,?_⟩
    rw [ret.ram]
    exact src.frame (savedData x h.stack)
  | large nz over =>
    rw [ite_eq_right nz,ite_eq_left over] at first
    refine first.weaken fun y ret => ⟨h.skipped (.inr rfl) ret,?_⟩
    rw [ret.ram]
    exact src.frame (savedData x h.stack)
  | run nz room path fit =>
    rw [ite_eq_right nz,ite_eq_right (Nat.not_lt_of_ge room)] at first
    have bound : len.toNat ≤ 4096 := by rw [← h.length]; exact h.limit
    exact first.bind fun _ lim => ByteTrack.within hw safe h lim room path fit own fs live
      (endMiss fit bound miss)

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
