import Kernel.Proofs.ProcessFilesPaths
import Kernel.Proofs.RamfsMetadata

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {len : Nat} {w : InitialWorld} {u : Inode}

theorem workName (h : Ramfs.WorkNode m) :
    memLoad m (inodeAddr 3 + 40) 40 = 0x006b726f77 := by
  have digits : ∀ i : Fin 4,
      pinnedByte (0x20c02d - 0x1ff000 + i.val) = storedByte (0x006b726f77#40) i.val :=
    by decide +kernel
  change memLoad m (bump 0x228c40) 40 = _
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  rw [show bump 0x228c40 + BitVec.ofNat 64 i = bump (0x228c40+i) from bump_add _ _]
  by_cases lt : i < 4
  · have letter := h.name i lt
    change peek m (bump (0x228c40+i)) = some (fixedAt (bump (0x20c02d+i))) at letter
    rw [fixedAt,show (bump (0x20c02d+i)).toNat = 0x20c02d+i from
      addr_nat (by omega), show 0x20c02d+i-0x1ff000 = 0x20c02d-0x1ff000+i by omega,
      digits ⟨i,lt⟩] at letter
    exact congrArg (fun b : Option UInt8 => b.getD 0) letter
  · have last : i = 4 := by omega
    subst i
    have nul := storedByte_memLoad m 0x228c44 (n := 8) 0 (by decide)
    rw [h.nul,BitVec.add_zero] at nul
    exact nul.symm

theorem initialEmpty (h : Ramfs.Installed len m) (hu : u.val < 2) : size m u = 0 := by
  rw [size_read]
  rcases (show u.val = 0 ∨ u.val = 1 by omega) with zero | one
  · rw [zero,show inoSize m 0 = 0 from h.root.size]; rfl
  · rw [one,show inoSize m 1 = 0 from h.secret.size]; rfl

theorem Fixed.block (f : Fixed m n) (hu : u.val < 3) {j : Nat} (hj : j < 2048) :
    inoBlk m u.val j = inoBlk n u.val j := by
  have eq := f u.val hu (104 + 4 * j) 32 (by omega)
  unfold inodeAddr at eq
  rw [← BitVec.ofNat_add,← Nat.add_assoc] at eq
  exact eq

theorem Fixed.payload (f : Fixed m n) (hw : valid w) (key : FsRun.Protected w m)
    (body : Frame (w.inPayload 3) m n) (i : Nat) (lt : i < size m 2) :
    byte n 2 i = byte m 2 i := by
  have limit := (key_length hw).2.1
  rw [size_read] at lt
  change i < (inoSize m 2).toNat at lt
  rw [key.key_size,bump,addr_nat (by omega)] at lt
  have idx : i / 4096 < 2048 := by omega
  have used : i / 4096 < FsRun.keyPages w := by unfold FsRun.keyPages; omega
  have blk := f.block (u := 2) (by decide) idx
  change inoBlk m 2 _ = inoBlk n 2 _ at blk
  have page : (inoBlk m 2 (i / 4096)).toNat = i / 4096 + 1 := by
    rw [key.key_blk _ idx,ite_eq_left used,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have pa : (0x100000000 + BitVec.ofNat 64 i).toNat = 0x100000000 + i :=
    addr_sum _ _ (by change 0x100000000 + i < _; omega)
  have secret := (payload_iff hw 3 (0x100000000 + BitVec.ofNat 64 i)).mpr
    ⟨rfl,by omega,by omega⟩
  have place : i / 4096 * 4096 + i % 4096 = i := by omega
  have address (r : Ram) := block_read r 2 idx
  have after := address n
  have before := address m
  change _ = (inoBlk n 2 (i / 4096)).toNat at after
  change _ = (inoBlk m 2 (i / 4096)).toNat at before
  rw [← blk,page] at after
  rw [page] at before
  simp only [byte,after,before,Nat.add_one_ne_zero,↓reduceIte,Nat.add_sub_cancel,place]
  exact congrArg (fun v : Option UInt8 => v.getD 0) (body _ secret)

theorem Fixed.data (f : Fixed m n) (hw : valid w) (key : FsRun.Protected w m)
    (empty : ∀ v : Inode, v.val < 2 → size m v = 0)
    (body : Frame (w.inPayload 3) m n) (hu : u.val < 3) : contents n u = contents m u := by
  apply List.ext_getElem
  · simp only [contents,List.length_ofFn,f.len hu]
  intro i _ hi
  rw [contents,List.length_ofFn] at hi
  by_cases small : u.val < 2
  · rw [empty _ small] at hi
    omega
  have eq : u = 2 := Fin.ext (show u.val = 2 by omega)
  subst u
  simp only [contents,List.getElem_ofFn]
  exact f.payload hw key body i hi

theorem outside (hw : valid w) (key : FsRun.Protected w m)
    (empty : ∀ v : Inode, v.val < 2 → size m v = 0)
    (start : Namespace m) (now : Namespace n) (f : Fixed m n)
    (body : Frame (w.inPayload 3) m n) (path : Path) (out : Outside path) (u : Inode) :
    (AtPath n path u ↔ AtPath m path u) ∧
    (AtPath m path u → generation n u = generation m u ∧ mode n u = mode m u ∧
      owner n u = owner m u ∧ contents n u = contents m u) := by
  refine ⟨⟨fun lookup => f.symm.lookup now lookup out,fun lookup => f.lookup start lookup out⟩,?_⟩
  intro lookup
  have small := start.bound lookup out
  exact ⟨f.symm.gen small,f.symm.perm small,f.symm.uid small,f.data hw key empty body small⟩

end Kernel.Proofs.Direct.ProcessFiles
