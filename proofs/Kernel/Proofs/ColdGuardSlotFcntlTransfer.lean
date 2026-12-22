import Kernel.Proofs.ColdGuardSlotFcntlCopy

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {p : Fin 16} {n : BitVec 16} {s dst fd ret : Addr}

theorem Stack.lower {sp : Addr} (h : Stack sp) : 0x1220000 ≤ (sp-56).toNat := by
  have lo := h.1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 56 ≤ sp.toNat; omega))]
  change 0x1220000 ≤ sp.toNat - 56
  omega

theorem counted_frame (m : Ram) (ok : Valid n) :
    Frame (fun a => ¬ Window (refAddr n).toNat 4 a) m (counted m n) := by
  have bound := (ref_inside ok).1
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega) fun _ h l u => h ⟨l,u⟩

theorem counted_file (m : Ram) (p : Fin 16) (ok : Valid n) (small : fd.toNat < 32) :
    file (counted m n) p fd = file m p fd := by
  have a := slot_nat p small
  have b := ref_nat ok
  apply (counted_frame m ok).load
  exact ⟨by omega,by omega,fun _ _ _ h => by unfold Window at h; omega⟩

theorem put_frame (m : Ram) (p : Fin 16) (small : dst.toNat < 32) (n : BitVec 16)
    (b : BitVec 8) :
    Frame (fun a => ¬ Window (slotAddr (procAddr p) dst).toNat 3 a) m (put m p dst n b) := by
  have addr := slot_nat p small
  unfold put
  rw [flag_offset]
  refine Frame.afterWrite _ _ _ ?_ (by simp [BitVec.toNat_add]; omega) ?_
  · refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro a out l u
    exact out ⟨l,by omega⟩
  · simp [Window,BitVec.toNat_add]
    intros
    omega

theorem saves_file (area : Inside Workspace s 64) (lo : 0x1220000 ≤ s.toNat)
    (x : View) (p : Fin 16) (small : fd.toNat < 32) :
    file (saves s x) p fd = file x.ram p fd := by
  have addr := slot_nat p small
  apply (saves_frame area x).load
  exact ⟨by omega,by omega,fun _ _ _ h => by unfold Window at h; omega⟩

theorem flag_nat (p : Fin 16) (small : fd.toNat < 32) :
    (flagAddr p fd).toNat = (slotAddr (procAddr p) fd).toNat + 2 := by
  have addr := slot_nat p small
  rw [flag_offset]
  exact addr_sum _ 2 (by omega)

theorem saves_flags (area : Inside Workspace s 64) (lo : 0x1220000 ≤ s.toNat)
    (x : View) (p : Fin 16) (small : fd.toNat < 32) :
    flags (saves s x) p fd = flags x.ram p fd := by
  have addr := slot_nat p small
  have flag := flag_nat p small
  apply (saves_frame area x).load
  exact ⟨by omega,by omega,fun _ _ _ h => by unfold Window at h; omega⟩

theorem Words.copy (area : Inside Workspace s 64) (lo : 0x1220000 ≤ s.toNat)
    (word : memLoad x.ram (s+56) 64 = ret) (p : Fin 16) (small : dst.toNat < 32)
    (ok : Valid n) (b : BitVec 8) :
    Words s ret x (put (counted (saves s x) n) p dst n b) := by
  have addr := slot_nat p small
  have ref := ref_nat ok
  have high := ok.2
  refine (saves_words area word).frame area ?_
  refine Frame.trans ((counted_frame _ ok).mono ?_) ((put_frame _ p small n b).mono ?_)
  all_goals intro a h; unfold Window at *; omega

def copied (m : Ram) (p : Fin 16) (fd dst cmd : Addr) :=
  let n := file m p fd
  put (counted m n) p dst n (copiedFlag (flags m p fd) cmd)

structure Copied (x : View) (p : Fin 16) (dst : Addr) (y : View) : Prop where
  pc : y.pc = 0x202ffd
  regs : KeepsRegs [1,12,13,14,15] x.regs y.regs
  ram : y.ram = copied x.ram p x.regs[6] dst x.regs[2]

theorem copy (pc : x.pc = 0x202f7b) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) (ok : Valid (file x.ram p x.regs[6]))
    (ax : x.regs[0] = dst) (bound : dst.toNat < 32) (empty : file x.ram p dst = 0) :
    Cert 17 x (Copied x p dst) := by
  refine (load pc arg small).bind (m := 12) ?_
  intro a ld
  refine (increment ld.pc ok ld.src).bind (m := 8) ?_
  rintro b ⟨ip,br,bm⟩
  have rb : KeepsRegs [1,13,14,15] x.regs b.regs :=
    ld.regs.trans (br.mono (by simp))
  have empty' : file b.ram p dst = 0 := by
    rw [bm,ld.ram,counted_file _ p ok bound,empty]
  refine (checkFree ip ((rb 7 (by decide) (by decide)).trans arg)
    ((rb 0 (by decide) (by decide)).trans ax) bound empty').bind (m := 4) ?_
  rintro c ⟨cp,idx,cr,cm⟩
  have rc : KeepsRegs [1,12] a.regs c.regs := (br.mono (by simp)).trans cr
  have arg' := (cr 7 (by decide) (by decide)).trans ((rb 7 (by decide) (by decide)).trans arg)
  refine (install cp arg' idx bound).weaken ?_
  rintro d ⟨dp,dr,dm⟩
  refine ⟨dp,?_,?_⟩
  · refine (ld.regs.mono ?_).trans ((rc.mono ?_).trans (dr.mono ?_))
    all_goals intro i hi; simp at hi ⊢; omega
  · rw [dm,cm,bm,ld.ram,rc 14 (by decide) (by decide),rc 15 (by decide) (by decide),
      rc 13 (by decide) (by decide),ld.src,ld.bits,ld.clo]
    simp [copied,copiedFlag]

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
