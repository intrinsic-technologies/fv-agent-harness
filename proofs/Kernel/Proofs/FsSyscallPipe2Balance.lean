import Kernel.Proofs.FsSyscallPipe2Tables
import Kernel.Proofs.FsRecoveryFlags
import Kernel.Proofs.FsRecoveryForkTables
import Kernel.Proofs.PrepMapRead

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun (Balanced points)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

structure Installed (m r : Ram) (i : Fin 16) (f0 f1 : Fin 32) (j1 j2 : Fin 128) : Prop where
  cell0 : memLoad r (fdAddr lm i f0) 16 = BitVec.ofNat 16 (j1.val+1)
  cell1 : memLoad r (fdAddr lm i f1) 16 = BitVec.ofNat 16 (j2.val+1)
  cells : ∀ k d, ¬ (k = i ∧ (d = f0 ∨ d = f1)) →
    memLoad r (fdAddr lm k d) 16 = memLoad m (fdAddr lm k d) 16
  refs1 : memLoad r (openFileAddr lm j1.val) 32 = 1#32
  refs2 : memLoad r (openFileAddr lm j2.val) 32 = 1#32
  refs : ∀ idx : Fin 128, idx ≠ j1 → idx ≠ j2 →
    memLoad r (openFileAddr lm idx.val) 32 = memLoad m (openFileAddr lm idx.val) 32

variable {m r : Ram} {i : Fin 16} {f0 f1 : Fin 32} {j1 j2 : Fin 128}

theorem cell_val (m : Ram) (k : Fin 16) (d : Fin 32) :
    (ramReadU16 m (fdAddr lm k d)).toNat = (memLoad m (fdAddr lm k d) 16).toNat := by
  rw [(FsRecovery.descriptor_reads m k d).1]
  rfl

theorem ref_val (m : Ram) (idx : Fin 128) :
    (ramReadU32 m (openFileAddr lm idx.val)).toNat = (memLoad m (openFileAddr lm idx.val) 32).toNat := by
  have := Direct.FsRun.file_nat idx.isLt
  rw [PrepMap.load32 m (by omega)]
  rfl

theorem cell_eq {k : Fin 16} {d : Fin 32}
    (h : memLoad r (fdAddr lm k d) 16 = memLoad m (fdAddr lm k d) 16) :
    ramReadU16 m (fdAddr lm k d) = ramReadU16 r (fdAddr lm k d) := by
  apply UInt16.toNat_inj.mp
  rw [cell_val,cell_val,h]

theorem fd_nat' (k : Fin 16) (d : Fin 32) :
    (fdAddr lm k d).toNat = 0x20d210 + 912 * k.val + 776 + 4 * d.val :=
  FsRecovery.Close.fd_nat k d

def firstOnly (m : Ram) (i : Fin 16) (f0 : Fin 32) (j1 : Fin 128) : Ram :=
  memStore (memStore m (fdAddr lm i f0) (BitVec.ofNat 16 (j1.val+1))) (openFileAddr lm j1.val) 1#32

theorem first_cell (k : Fin 16) (d : Fin 32) :
    memLoad (firstOnly m i f0 j1) (fdAddr lm k d) 16 =
      if k = i ∧ d = f0 then BitVec.ofNat 16 (j1.val+1) else memLoad m (fdAddr lm k d) 16 := by
  have a := fd_nat' k d
  have b := fd_nat' i f0
  have c := Direct.FsRun.file_nat j1.isLt
  have hk := k.isLt
  have hd := d.isLt
  have hi := i.isLt
  have hf := f0.isLt
  unfold firstOnly
  rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
  by_cases e : k = i ∧ d = f0
  · obtain ⟨rfl,rfl⟩ := e
    rw [ite_eq_left ⟨rfl,rfl⟩]
    exact read_back _ _ _ rfl (by decide)
  · rw [ite_eq_right e]
    apply read_past
    unfold Separate
    have ne : k.val ≠ i.val ∨ d.val ≠ f0.val := by
      by_cases ek : k = i
      · subst ek
        exact .inr fun h => e ⟨rfl,Fin.ext h⟩
      · exact .inl fun h => ek (Fin.ext h)
    omega

theorem first_ref (idx : Fin 128) :
    memLoad (firstOnly m i f0 j1) (openFileAddr lm idx.val) 32 =
      if idx = j1 then 1#32 else memLoad m (openFileAddr lm idx.val) 32 := by
  have a := Direct.FsRun.file_nat idx.isLt
  have b := fd_nat' i f0
  have c := Direct.FsRun.file_nat j1.isLt
  have hi := i.isLt
  have hf := f0.isLt
  unfold firstOnly
  by_cases e : idx = j1
  · subst e
    rw [ite_eq_left rfl]
    exact read_back _ _ _ rfl (by decide)
  · rw [ite_eq_right e]
    have ne : idx.val ≠ j1.val := fun h => e (Fin.ext h)
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    apply read_past
    unfold Separate
    omega

theorem cell_nat (m : Ram) (k : Fin 16) (d : Fin 32) {v : Nat} (hv : v < 2^16)
    (h : memLoad m (fdAddr lm k d) 16 = BitVec.ofNat 16 v) : (ramReadU16 m (fdAddr lm k d)).toNat = v := by
  rw [cell_val,h]
  simp
  omega

theorem ref_nat (m : Ram) (idx : Fin 128) {v : Nat} (hv : v < 2^32)
    (h : memLoad m (openFileAddr lm idx.val) 32 = BitVec.ofNat 32 v) :
    (ramReadU32 m (openFileAddr lm idx.val)).toNat = v := by
  rw [ref_val,h]
  simp
  omega

theorem balanced_installed (bal : Balanced m) (h : Installed m r i f0 f1 j1 j2)
    (free0 : memLoad m (fdAddr lm i f0) 16 = 0#16) (free1 : memLoad m (fdAddr lm i f1) 16 = 0#16)
    (zero1 : memLoad m (openFileAddr lm j1.val) 32 = 0#32)
    (zero2 : memLoad m (openFileAddr lm j2.val) 32 = 0#32)
    (ne : j1 ≠ j2) (fne : f0 ≠ f1) : Balanced r := by
  have hj1 := j1.isLt
  have hj2 := j2.isLt
  have nej : j1.val ≠ j2.val := fun e => ne (Fin.ext e)
  have b1 : Balanced (firstOnly m i f0 j1) := by
    refine bal.replace i f0 (fun k d sep => cell_eq ?_) fun idx => ?_
    · rw [first_cell,ite_eq_right]
      rintro ⟨rfl,rfl⟩
      rcases sep with s | s <;> exact s rfl
    · have p0 : points m idx i f0 = 0 := by
        unfold points
        rw [cell_nat m i f0 (v := 0) (by decide) (by rw [free0])]
        exact ite_eq_right (by omega)
      have p1 : points (firstOnly m i f0 j1) idx i f0 = if idx = j1 then 1 else 0 := by
        unfold points
        rw [cell_nat _ i f0 (v := j1.val+1) (by omega) (by rw [first_cell,ite_eq_left ⟨rfl,rfl⟩])]
        by_cases e : idx = j1
        · subst e; simp
        · have : j1.val ≠ idx.val := fun h => e (Fin.ext h).symm
          rw [ite_eq_right (by omega),ite_eq_right e]
      rw [p0,p1]
      by_cases e : idx = j1
      · subst e
        rw [ref_nat _ idx (v := 1) (by decide) (by rw [first_ref,ite_eq_left rfl]),
          ref_nat m idx (v := 0) (by decide) (by rw [zero1]),ite_eq_left rfl]
      · rw [ite_eq_right e,ref_val,ref_val,first_ref,ite_eq_right e]
  refine b1.replace i f1 (fun k d sep => ?_) fun idx => ?_
  · apply cell_eq
    rw [first_cell]
    by_cases e : k = i ∧ d = f0
    · obtain ⟨rfl,rfl⟩ := e
      rw [ite_eq_left ⟨rfl,rfl⟩,h.cell0]
    · rw [ite_eq_right e]
      refine h.cells k d ?_
      rintro ⟨rfl,hd⟩
      rcases hd with rfl | rfl
      · exact e ⟨rfl,rfl⟩
      · rcases sep with s | s <;> exact s rfl
  · have p0 : points (firstOnly m i f0 j1) idx i f1 = 0 := by
      unfold points
      rw [cell_nat _ i f1 (v := 0) (by decide) (by
        rw [first_cell,ite_eq_right (fun e => fne e.2.symm),free1])]
      exact ite_eq_right (by omega)
    have p1 : points r idx i f1 = if idx = j2 then 1 else 0 := by
      unfold points
      rw [cell_nat r i f1 (v := j2.val+1) (by omega) h.cell1]
      by_cases e : idx = j2
      · subst e; simp
      · have : j2.val ≠ idx.val := fun h => e (Fin.ext h).symm
        rw [ite_eq_right (by omega),ite_eq_right e]
    rw [p0,p1]
    by_cases e2 : idx = j2
    · subst e2
      rw [ite_eq_left rfl,ref_nat r idx (v := 1) (by decide) (by rw [h.refs2]),
        ref_nat _ idx (v := 0) (by decide) (by rw [first_ref,ite_eq_right (Ne.symm ne),zero2])]
    · rw [ite_eq_right e2]
      by_cases e1 : idx = j1
      · subst e1
        rw [ref_nat r idx (v := 1) (by decide) (by rw [h.refs1]),
          ref_nat _ idx (v := 1) (by decide) (by rw [first_ref,ite_eq_left rfl])]
      · rw [ref_val,ref_val,h.refs idx e1 e2,first_ref,ite_eq_right e1]

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
