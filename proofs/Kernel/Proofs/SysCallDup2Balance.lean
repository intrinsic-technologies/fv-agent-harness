import Kernel.Proofs.SysCallDup2InstallTables
import Kernel.Proofs.SysCallDup2StoreRetention

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.FsRun (Balanced points number)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ObjectArea PutEffect Room)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags refAddr ref_nat slot_nat
  flag_nat Caller)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

variable {m r : Ram} {n : BitVec 16} {p : Fin 16} {x y : View} {ret : Addr}

theorem refs_counted_eq (ok : Valid n) (j : Fin 128)
    (b : (openFile m j).refs ≤ 512) :
    (openFile (counted m n) j).refs = (openFile m j).refs + (if j.val = n.toNat - 1 then 1 else 0) := by
  have hj := j.isLt
  have hn := ok.2
  have a := fileField_toNat (i := j.val) (off := 0) (by omega)
  have rn := ref_nat ok
  rw [refs_load,refs_load] at *
  unfold counted
  by_cases e : j.val = n.toNat - 1
  · have same : refAddr n = fileField j.val 0 := BitVec.eq_of_toNat_eq (by rw [rn,a]; omega)
    rw [same,Kernel.Proofs.KernelObjects.Ramfs.memLoad_memStore_same32,ite_eq_left e]
    bv_omega
  · rw [read_past,ite_eq_right e]
    · rfl
    · unfold Separate
      rw [rn,a]
      omega

theorem refs_objects (fr : Frame ObjectArea m r) (j : Fin 128) :
    (openFile r j).refs = (openFile m j).refs := by
  rw [FsRecovery.Close.same_file fr j]

theorem put_slot_value {d : Addr} (small : d.toNat < 32) (m : Ram) (v : BitVec 16) (b : BitVec 8) :
    (ramReadU16 (Fcntl.put m p d v b) (fdAddr lm p ⟨d.toNat,small⟩)).toNat = v.toNat := by
  rw [slot_u16 _ p small]
  have addr := slot_nat p small
  have flag := flag_nat p small
  unfold file Fcntl.put
  rw [read_past]
  · rw [Kernel.Proofs.KernelObjects.Ramfs.memLoad_memStore_same16]
  · unfold Separate; omega

theorem frame_slots (b : Body x y) (c : Caller x p ret) (q : Fin 16) (f : Fin 32) :
    ramReadU16 x.ram (fdAddr lm q f) = ramReadU16 (frame (x.regs[4]-40) y) (fdAddr lm q f) := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have bound := area.1
  rw [← b.ram]
  exact ((slot_same (frame_frame area y) q f fun k hk w => by
    unfold Window at w; rw [slot_low q f k hk] at w; have := q.isLt; have := f.isLt; omega).1).symm

theorem counted_slots (ok : Valid n) (m : Ram) (q : Fin 16) (f : Fin 32) :
    ramReadU16 (counted m n) (fdAddr lm q f) = ramReadU16 m (fdAddr lm q f) := by
  have rn := ref_nat ok
  have hn := ok.2
  refine (slot_same (P := fun a => a.toNat < 0x211d60) ?_ q f fun k hk => ?_).1
  · unfold counted
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro a ha lo _
    omega
  · rw [slot_low q f k hk]; have := q.isLt; have := f.isLt; omega

theorem frame_refs (b : Body x y) (c : Caller x p ret) (j : Fin 128) :
    (openFile (frame (x.regs[4]-40) y) j).refs = (openFile x.ram j).refs := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have hj := j.isLt
  have fw : Frame (Window (0x211d60 + 24*j.val) 4) y.ram (frame (x.regs[4]-40) y) :=
    (frame_frame area y).mono fun q hq => by unfold Window at hq ⊢; have := area.1; omega
  rw [refs_frame j fw,b.ram]

theorem empty_balanced (b : Body x y) (c : Caller x p ret) (bal : Balanced x.ram)
    (small2 : x.regs[2].toNat < 32) (ok : Valid (file x.ram p x.regs[6]))
    (empty : file x.ram p x.regs[2] = 0) : Balanced (emptyRam x y p) := by
  have okn : Valid (file y.ram p y.regs[6]) := by rw [file_body b]; exact ok
  have y2 : y.regs[2] = x.regs[2] := b.regs 2 (by decide) (by decide)
  apply bal.replace p ⟨x.regs[2].toNat,small2⟩
  · intro q f h
    have e : (q,f) ≠ (p,⟨x.regs[2].toNat,small2⟩) := by
      intro e
      rw [Prod.mk.injEq] at e
      rcases h with h | h
      · exact h e.1
      · exact h e.2
    unfold emptyRam
    rw [(put_other small2 _ _ _ q f e).1,counted_slots okn,← frame_slots b c q f]
  · intro idx
    rw [← FsRecovery.file_refs,← FsRecovery.file_refs]
    unfold emptyRam
    rw [refs_objects (put_objects small2 _ _ _) idx,
      refs_counted_eq okn idx (by rw [frame_refs b c idx]; exact refs_bound bal idx),
      frame_refs b c idx]
    unfold points
    rw [put_slot_value small2,slot_u16 x.ram p small2,empty]
    have v := okn.1
    rw [file_body b] at v ⊢
    simp only [BitVec.toNat_setWidth]
    by_cases e : idx.val = (file x.ram p x.regs[6]).toNat - 1
    · rw [ite_eq_left e]
      simp
      omega
    · rw [ite_eq_right e]
      simp
      omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
