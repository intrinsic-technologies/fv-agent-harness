import Kernel.Proofs.SysCallDup2Balance

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.FsRun (Balanced points number)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ObjectArea PutEffect Room)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags Caller Stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
local notation "lm" => KernelLinkMap.pinned

variable {x y : View} {p : Fin 16} {ret : Addr}

theorem release_balanced (b : Body x y) (c : Caller x p ret) (bal : Balanced x.ram)
    (deep : 0x1220060 ≤ x.regs[4].toNat)
    (small2 : x.regs[2].toNat < 32) (ok : Valid (file x.ram p x.regs[6]))
    (occ : file x.ram p x.regs[2] ≠ 0) (tables : FdTables x.ram)
    {bp bx : Addr} {words : Nat} {mid : Ram}
    (put : PutEffect (callRam x y p) ((x.regs[4]-40)-8) bp bx
      (targetIndex x p occ (file_bound tables p small2)) words mid)
    (a : BitVec 16) (f : BitVec 8) (srcA : a = file x.ram p x.regs[6]) :
    Balanced (Fcntl.put mid p x.regs[2] a f) := by
  have okn : Valid (file y.ram p y.regs[6]) := by rw [file_body b]; exact ok
  have stk := c.stack
  unfold Stack at stk
  have sdown : (x.regs[4]-40).toNat = x.regs[4].toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 40 ≤ x.regs[4].toNat; omega))]
    rfl
  have st : Room (x.regs[4]-40) 48 := by unfold Room; omega
  have st' : Room ((x.regs[4]-40)-8) 40 := Room.next st
  have down : ((x.regs[4]-40)-8).toNat = x.regs[4].toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ (x.regs[4]-40).toNat; omega)),
      sdown]
    change x.regs[4].toNat - 40 - 8 = _
    omega
  have jdef : (file x.ram p x.regs[2]).toNat =
      (targetIndex x p occ (file_bound tables p small2)).val + 1 := by
    have nz : (file x.ram p x.regs[2]).toNat ≠ 0 := fun h => occ (BitVec.eq_of_toNat_eq h)
    show _ = ((file x.ram p x.regs[2]).toNat - 1) + 1
    omega
  generalize targetIndex x p occ (file_bound tables p small2) = j at put jdef
  have pushLow : Frame (fun a => a.toNat < 0x222ae0)
      (Fcntl.put (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) p x.regs[2] 0 0)
      (callRam x y p) := by
    unfold callRam
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q hq lo _
    rw [down] at lo
    omega
  have callRefs (idx : Fin 128) : (openFile (callRam x y p) idx).refs =
      (openFile x.ram idx).refs + (if idx.val = (file x.ram p x.regs[6]).toNat - 1 then 1 else 0) := by
    rw [refs_objects (pushLow.mono fun q hq => by unfold ObjectArea at hq; omega) idx,
      refs_objects (put_objects small2 _ _ _) idx,
      refs_counted_eq okn idx (by rw [frame_refs b c idx]; exact refs_bound bal idx),
      frame_refs b c idx,file_body b]
  apply bal.replace p ⟨x.regs[2].toNat,small2⟩
  · intro q f' h
    have e : (q,f') ≠ (p,⟨x.regs[2].toNat,small2⟩) := by
      intro e
      rw [Prod.mk.injEq] at e
      rcases h with h | h
      · exact h e.1
      · exact h e.2
    have hq := q.isLt
    have hf := f'.isLt
    rw [(put_other small2 _ _ _ q f' e).1,
      (slot_same (put.low st') q f' fun k hk => by rw [slot_low q f' k hk]; omega).1,
      (slot_same pushLow q f' fun k hk => by rw [slot_low q f' k hk]; omega).1,
      (put_other small2 _ _ _ q f' e).1,counted_slots okn,← frame_slots b c q f']
  · intro idx
    rw [← FsRecovery.file_refs,← FsRecovery.file_refs,refs_objects (put_objects small2 _ _ _) idx]
    unfold points
    rw [put_slot_value small2,slot_u16 x.ram p small2,jdef,srcA]
    have v := ok.1
    have cr := callRefs idx
    by_cases ej : idx = j
    · rw [ej] at cr ⊢
      have r := put.references st'
      rw [cr] at r
      split at r <;> (repeat' split) <;> omega
    · rw [put.other st' ej,cr]
      have ne : j.val ≠ idx.val := fun h => ej (Fin.ext h.symm)
      repeat' split
      all_goals omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
