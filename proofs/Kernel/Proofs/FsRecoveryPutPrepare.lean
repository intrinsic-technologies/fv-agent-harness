import Kernel.Proofs.FsRecoveryPutFrame
import Kernel.Proofs.FsRecoveryPutReturn

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable {m n : Ram} {x y : View} {words : Nat} {s bp bx : Addr} {j : Fin 128}

def pushed (m : Ram) (s bp bx : Addr) (j : Fin 128) :=
  save3 (decremented m j) s bp bx (BitVec.ofNat 64 (3*j.val))

theorem Room.after3 (st : Room s 40) : Room (s-8-8-8) 16 :=
  Room.next (n := 16) (Room.next (n := 24) (Room.next (n := 32) st))

theorem pushed_load (st : Room s 40) (m : Ram) (bp bx : Addr) (j : Fin 128) (off : Nat)
    (lo : 4 ≤ off) (hi : off ≤ 8) :
    memLoad (pushed m s bp bx j) (fileField j off) 32 = memLoad m (fileField j off) 32 := by
  have a := fileField_toNat (i := j.val) (off := off) (by omega)
  have b := fileField_toNat (i := j.val) (off := 0) (by omega)
  rw [pushed,save3_load st (by decide) (by omega),decremented]
  exact load_apart _ (by omega) (by omega) (by omega)

theorem dec_frame (m : Ram) (j : Fin 128) :
    RamWriteFrame m (decremented m j) [⟨(fileField j 0).toNat,4⟩] := by
  have := fileField_toNat (i := j.val) (off := 0) (by omega)
  exact store_frame _ _ _ (by omega)

theorem dec_inv (inv : RamfsInv words m) (j : Fin 128) :
    RamfsInv words (decremented m j) := by
  have := fileField_toNat (i := j.val) (off := 0) (by omega)
  exact inv.frame_off (dec_frame m j) (by simp; omega)

theorem pushed_inv (st : Room s 40) (inv : RamfsInv words m) (bp bx : Addr) (j : Fin 128) :
    RamfsInv words (pushed m s bp bx j) := by
  have := st.three (by decide)
  apply (dec_inv inv j).frame_high (save3_frame st (by decide) _ _ _ _)
  unfold Room at st
  simp
  omega

theorem pushed_words (st : Room s 40) (m : Ram) (bp bx : Addr) (j : Fin 128) :
    memLoad (pushed m s bp bx j) (s-8) 64 = bp ∧
    memLoad (pushed m s bp bx j) (s-8-8) 64 = bx ∧
    memLoad (pushed m s bp bx j) s 64 = memLoad m s 64 := by
  obtain ⟨a,b,_,c⟩ := save3_words st (by decide) (decremented m j) bp bx (BitVec.ofNat 64 (3*j.val))
  refine ⟨a,b,c.trans ?_⟩
  have := fileField_toNat (i := j.val) (off := 0) (by omega)
  unfold Room at st
  exact load_apart _ (by omega) (by omega) (by omega)

abbrev LastEffect (m : Ram) (s bp bx : Addr) (j : Fin 128) (words : Nat) (n : Ram) :=
  Released (pushed m s bp bx j) (s-8-8-8) (s-8) (tag m j) (obj m j) words n

theorem released_words (st : Room s 40) (h : LastEffect m s bp bx j words n) :
    memLoad n (s-8) 64 = bp ∧ memLoad n (s-8-8) 64 = bx ∧
    memLoad n s 64 = memLoad m s 64 := by
  obtain ⟨a,b,c⟩ := pushed_words st m bp bx j
  have := st.three (by decide)
  have stack := st.after3
  unfold Room at st
  exact ⟨(h.stack stack (a := s-8) (by omega) (by omega)).trans a,
    (h.stack stack (a := s-8-8) (by omega) (by omega)).trans b,
    (h.stack stack (a := s) (by omega) (by omega)).trans c⟩

structure Prepared (x : View) (s : Addr) (j : Fin 128) (z : View) : Prop where
  pc : z.pc = kindTarget (tag x.ram j)
  row : z.regs[0] = BitVec.ofNat 64 (3*j.val)
  rcx : z.regs[1] = (tag x.ram j).setWidth 64
  ptr : z.regs[3] = fileField j 4
  sp : z.regs[4] = s-8-8-8
  bp : z.regs[5] = s-8
  keep : KeepsRegs [0,1,2,3,4,5] x.regs z.regs
  ram : z.ram = pushed x.ram s x.regs[5] x.regs[3] j

theorem prepare (h : Dropped x j y) (last : refs x.ram j = 1)
    (sp : x.regs[4] = s) (st : Room s 40) : Cert 9 y (Prepared x s j) := by
  have ip := h.pc.trans (ite_eq_left last)
  have stack := (h.keep 4 (by decide) (by decide)).trans sp
  refine (push ip stack st).bind (m := 5) ?_
  intro z hz
  have row := (hz.keep 0 (by decide) (by decide)).trans h.row
  have mem : z.ram = pushed x.ram s x.regs[5] x.regs[3] j := by
    rw [hz.ram,h.ram,h.keep 5 (by decide) (by decide),h.keep 3 (by decide) (by decide),h.row]
    rfl
  have same : tag z.ram j = tag x.ram j := by
    rw [mem]
    exact pushed_load st _ _ _ _ _ (by decide) (by decide)
  apply (inspect hz.pc row).weaken
  intro t ht
  refine ⟨?_,(ht.keep 0 (by decide) (by decide)).trans row,?_,ht.ptr,
    (ht.keep 4 (by decide) (by decide)).trans hz.sp,
    (ht.keep 5 (by decide) (by decide)).trans hz.bp,?_,ht.ram.trans mem⟩
  · rw [ht.pc,same]
  · rw [ht.rcx,same]
  · intro k hk free
    simp at free
    exact (ht.keep k hk (by simp; omega)).trans
      ((hz.keep k hk (by simp; omega)).trans (h.keep k hk (by simp; omega)))

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
