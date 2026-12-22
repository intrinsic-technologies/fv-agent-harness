import Kernel.Proofs.KernelObjects.ElfLoader
import Kernel.Proofs.Memory

namespace Kernel.Proofs.Direct.ProcRecovery
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def pageChunk (cur left : Addr) : Addr :=
  let page := 0x1000 - ((cur.setWidth 32 &&& 0xfff#32).setWidth 64)
  if condHolds 3 (cmpSpec page left) then left else page

def copyCount (va memsz filesz done : Addr) : Addr :=
  let first := pageChunk (done + va) (memsz - done)
  if condHolds 6 (subSpec filesz done).2 then first
  else if condHolds 2 (cmpSpec first (filesz - done)) then first else filesz - done

def oob (size start len : Addr) : BitVec 8 :=
  (if (size - start).toNat < len.toNat then 1 else 0) |||
  (if size.toNat < start.toNat then 1 else 0)

theorem zero_fill_iff (filesz done : Addr) :
    condHolds 6 (subSpec filesz done).2 = true ↔ filesz.toNat ≤ done.toNat := by
  rw [condHolds_6, Refine.subSpec_CF, Refine.subSpec_ZF, Refine.toNat_lt_or_beq,
    decide_eq_true_eq]

structure CopyStep (va memsz off filesz size done count : Addr) : Prop where
  positive : 0 < count.toNat
  current : (done + va).toNat = va.toNat + done.toNat
  page : (done + va).toNat % 4096 + count.toNat ≤ 4096
  lower : userVaBase.toNat ≤ (done + va).toNat
  upper : (done + va).toNat + count.toNat ≤ userMmapBase.toNat
  next : (done + count).toNat = done.toNat + count.toNat
  fits : (done + count).toNat ≤ memsz.toNat
  decreases : memsz.toNat - (done + count).toNat < memsz.toNat - done.toNat
  file : done.toNat < filesz.toNat →
    (done + off).toNat = off.toNat + done.toNat ∧
    (done + count).toNat ≤ filesz.toNat ∧ oob size (done + off) count = 0

theorem copy_step {m : Ram} {ph size done : Addr} (h : PhdrValid m ph size)
    (more : done.toNat < (phMemsz m ph).toNat) :
    let va := phVa m ph
    let len := phMemsz m ph
    let filesz := phFilesz m ph
    CopyStep va len (phOff m ph) filesz size done (copyCount va len filesz done) := by
  obtain ⟨_,_,offset,read,lo,hi,room⟩ := h
  have range := copy_cur_bounds lo hi room more
  have rem : 0 < (phMemsz m ph - done).toNat := by rw [range.2.2]; omega
  have first := copy_chunk1_bounds (done + phVa m ph) (phMemsz m ph - done) rem
  let q := pageChunk (done + phVa m ph) (phMemsz m ph - done)
  change 0 < q.toNat ∧ q.toNat ≤ 4096 - (done + phVa m ph).toNat % 4096 ∧
    q.toNat ≤ (phMemsz m ph - done).toNat at first
  let c := copyCount (phVa m ph) (phMemsz m ph) (phFilesz m ph) done
  have selected : 0 < c.toNat ∧ c.toNat ≤ q.toNat ∧
      (done.toNat < (phFilesz m ph).toNat →
        c.toNat ≤ (phFilesz m ph).toNat - done.toNat) := by
    unfold c copyCount
    dsimp only
    split
    · rename_i fill
      have full := (zero_fill_iff _ _).mp fill
      exact ⟨first.1,Nat.le_refl _,fun early => False.elim (by omega)⟩
    · rename_i file
      have small : done.toNat < (phFilesz m ph).toNat :=
        Nat.lt_of_not_ge (mt (zero_fill_iff _ _).mpr file)
      obtain ⟨pos,bound,fit,_⟩ := copy_chunk2_bounds first.1 small
      exact ⟨pos,bound,fun _ => fit⟩
  have len := first.2.2
  rw [range.2.2] at len
  obtain ⟨next,fit,dec⟩ := copy_done_step more selected.1 (Nat.le_trans selected.2.1 len)
  have cur : (done + phVa m ph).toNat = (phVa m ph).toNat + done.toNat := by
    have limit := userMmapBase.isLt
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  change CopyStep (phVa m ph) (phMemsz m ph) (phOff m ph) (phFilesz m ph) size done c
  refine ⟨selected.1,cur,by omega,range.1,by omega,next,fit,dec,?_⟩
  intro early
  have clipped := selected.2.2 early
  have start : (done + phOff m ph).toNat = (phOff m ph).toNat + done.toNat := by
    have limit := size.isLt
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  refine ⟨start,by omega,?_⟩
  apply (oob_flag_or_eq_zero_iff _ _ c).mpr
  omega

end Kernel.Proofs.Direct.ProcRecovery
