import Kernel.Proofs.ProcessFilesWriteLeafUpdate
import Kernel.Proofs.ProcessFilesWriteLeafSplice

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.Ramfs
open FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
open SlotModel.DwordCompare.Write (kbuf)
open ProcessView.Files (Inode contents size byte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {x : View} {m a r t : Ram} {i p k pos : Nat} {s off : Addr}
  {u : Inode}

private theorem afterSize (hi : i < 256) (fits : off.toNat+k ≤ 0x800000)
    (fr : Frame Metadata r t) (u : Inode) :
    size (resized t i off k) u =
      if u.val = i ∧ 0 < k then max (inoSize r u.val).toNat (off.toNat+k)
      else (inoSize r u.val).toNat := by
  rw [size_read,resized]
  by_cases same : u.val = i
  · subst i
    rw [modelSize fr u.isLt]
    split
    · rw [modelSize fr u.isLt]
      split <;> omega
    rw [inoSize,word64_at,bump,addr_sum _ _ (by omega)]
    split <;> omega
  rw [ite_eq_right (show ¬ (u.val = i ∧ 0 < k) from fun h => same h.1)]
  split
  · rw [modelSize fr u.isLt]
  have si : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have su : (inodeAddr u.val + 8).toNat = (inodeAddr u.val).toNat + 8 :=
    fieldAddr_toNat u.isLt (c := 8) (by decide)
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds u.isLt
  have := inodeAddr_apart u.isLt hi same
  have eq : inoSize (memStore t (inodeAddr i+8) (off+bump k)) u.val = inoSize t u.val :=
    read_past _ _ _ _ _ (by unfold Separate; omega)
  rw [eq,modelSize fr u.isLt]

private theorem afterByte (hi : i < 256) (fs : RamfsInv poolWords r) (fr : Frame Metadata r t)
    (off : Addr) (k : Nat) (hp : p/4096 < 2048) (u : Inode) :
    byte (resized t i off k) u p = sample r t u.val p := by
  have si : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds u.isLt
  have := blkAddr_bounds u.isLt hp
  have eq : inoBlk (resized t i off k) u.val (p/4096) = inoBlk r u.val (p/4096) := by
    refine Eq.trans ?_ (modelSlot fr u.isLt hp)
    unfold resized
    split
    · rfl
    unfold inoBlk
    apply read_past
    unfold Separate
    by_cases same : i = u.val
    · subst i
      omega
    have := inodeAddr_apart hi u.isLt same
    omega
  have pool : PoolFrame t (resized t i off k) := by
    unfold resized
    split
    · exact Frame.refl _
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q h _ _
    have lo : 0x100000000 ≤ q.toNat := h.1
    omega
  rw [← sampleAt _ u hp]
  simp only [sample,eq]
  exact sampleFrame fs u.isLt hp pool

private theorem listUpdate {new : Ram} (len : size new u = max (size m u) (pos+k))
    (read : ∀ p, p < size new u → byte new u p =
      if pos ≤ p ∧ p < pos+k then ramReadByte a (kbuf+bump (p-pos))
      else if size m u ≤ p ∧ p < pos then 0 else byte m u p) :
    contents new u = (contents m u).take pos ++ List.replicate (pos-size m u) 0 ++
      payload a k ++ (contents m u).drop (pos+k) := by
  let pre := (contents m u).take pos
  let pad : List UInt8 := List.replicate (pos-size m u) 0
  let data := payload a k
  have preLen : pre.length = min pos (size m u) := by simp only [pre,contents,List.length_take,List.length_ofFn]
  have gapLen : (pre ++ pad).length = pos := by
    rw [List.length_append,preLen]
    simp only [pad,List.length_replicate]
    omega
  have front : (pre ++ pad ++ data).length = pos+k := by
    rw [List.length_append,gapLen]
    simp only [data,payload,List.length_ofFn]
  change contents new u = pre ++ pad ++ data ++ (contents m u).drop (pos+k)
  apply List.ext_getElem
  · rw [List.length_append,front,List.length_drop]
    simp only [contents,List.length_ofFn,len]
    omega
  intro p hn _
  have lt : p < size new u := by simpa only [contents,List.length_ofFn] using hn
  by_cases atEnd : p < pos+k
  · rw [List.getElem_append_left (by omega : p < (pre ++ pad ++ data).length)]
    by_cases before : p < pos
    · rw [List.getElem_append_left (by omega : p < (pre ++ pad).length)]
      by_cases old : p < size m u
      · rw [List.getElem_append_left (by omega : p < pre.length)]
        simp only [pre,List.getElem_take,contents,List.getElem_ofFn,read p lt]
        repeat' first | rfl | omega | split
      rw [List.getElem_append_right (by omega : pre.length ≤ p)]
      simp only [pad,List.getElem_replicate,contents,List.getElem_ofFn,read p lt]
      repeat' first | rfl | omega | split
    rw [List.getElem_append_right (by omega : (pre ++ pad).length ≤ p)]
    simp only [data,payload,contents,List.getElem_ofFn,read p lt,gapLen]
    repeat' first | rfl | omega | split
  rw [List.getElem_append_right (by omega : (pre ++ pad ++ data).length ≤ p)]
  simp only [List.getElem_drop,contents,List.getElem_ofFn,read p lt,front]
  rw [show pos+k+(p-(pos+k)) = p by omega]
  repeat' first | rfl | omega | split

theorem contentsAfter (old : Blocks m) (fs : RamfsInv poolWords m) (wr : Writer x s i)
    (md : Frame Metadata m x.ram) (pool : PoolFrame m x.ram) (fit : k ≤ x.regs[1].toNat)
    (pad : Padded x i a) (seq : Sequence w x s i m 0 a r k t) (fr : Frame Metadata r t)
    (u : Inode) :
    let pos := x.regs[6].toNat
    contents (resized t i x.regs[6] k) u =
      if u.val = i ∧ 0 < k then
        (contents m u).take pos ++ List.replicate (pos - size m u) 0 ++
          payload x.ram k ++ (contents m u).drop (pos+k)
      else contents m u := by
  dsimp only
  have room := wr.room
  have fits : x.regs[6].toNat+k ≤ 0x800000 := by omega
  obtain ⟨_,sz,finalFs,_⟩ := sampleSequence wr u.isLt (p := 0) (by decide) seq fs old.toOwned
  have len := afterSize wr.hi fits fr u
  rw [sz,← size_read] at len
  have bounded : size m u ≤ 0x800000 := by rw [size_read]; exact fs.size _ u.isLt
  have endBound : size (resized t i x.regs[6] k) u ≤ 0x800000 := by
    rw [len]
    split <;> omega
  have bytes (p : Nat) (lt : p < size (resized t i x.regs[6] k) u) :
      byte (resized t i x.regs[6] k) u p =
        if u.val = i ∧ x.regs[6].toNat ≤ p ∧ p < x.regs[6].toNat+k then
          ramReadByte x.ram (kbuf+bump (p-x.regs[6].toNat))
        else if u.val = i ∧ (inoSize m i).toNat ≤ p ∧ p < x.regs[6].toNat then 0
        else byte m u p := by
    have hp : p/4096 < 2048 := by omega
    have read := (sampleSequence wr u.isLt hp seq fs old.toOwned).2.2.2
    rw [afterByte wr.hi finalFs fr _ _ hp,read,Nat.add_zero,
      samplePadding old fs wr md pad u.isLt hp,sampleFrame fs u.isLt hp pool,sampleAt _ u hp]
  by_cases changed : u.val = i ∧ 0 < k
  · rw [ite_eq_left changed] at len ⊢
    apply listUpdate len
    intro p lt
    rw [bytes p lt,← changed.1,← size_read]
    simp
  rw [ite_eq_right changed] at len ⊢
  apply List.ext_getElem
  · simp only [contents,List.length_ofFn,len]
  intro p hn _
  have lt : p < size (resized t i x.regs[6] k) u := by
    simpa only [contents,List.length_ofFn] using hn
  simp only [contents,List.getElem_ofFn,bytes p lt]
  split
  · omega
  split
  · rename_i hit
    have oldSize := size_read m u
    rw [hit.1] at oldSize
    omega
  rfl

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
