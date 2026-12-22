import Kernel.Proofs.NicAdminStrnlen

namespace Kernel.Proofs.Direct.NicAdmin.Strnlen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20700e : Site 0x20700e (Form.move 0x48 0xf0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Strnlen

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
slot_rule NicAdmin.Strnlen.ip20700e
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.NicAdmin.Strnlen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem Loop.last {rs : Direct.ProcessRun.Regs} {m : Ram} {y : View}
    (h : Loop rs m 59 y)
    (name : Inside Inputs rs[7] 60) (low : rs[7].toNat + 60 ≤ 0x1220000)
    (nz : memLoad m (rs[7] + bump 59) 8 ≠ 0)
    (ret : memLoad m 0x123fea8 64 = 0x204f24) :
    SlotModel.SysTransition.History.Safe.Proof 8 y (Done rs m 60) := by
  have addr : y.ea (.sib 7 (some 0) 0 .none) 4 = rs[7] + bump 59 := by
    simp [View.ea,View.reg,Disp.value,h.idx,h.src]
  have at_t : (rs[7] + bump 59).toNat = rs[7].toNat + 59 := by
    rw [bump,addr_sum _ _ (by omega)]
  have byte : memLoad y.ram (rs[7] + bump 59) 8 ≠ 0 := by
    rw [h.mem,byte_kept _ _ (by omega)]
    exact nz
  have saved : memLoad y.ram 0x123fea0 64 = rs[5] := by
    rw [h.mem]
    exact word64_at _ _ _
  have word : memLoad y.ram 0x123fea8 64 = 0x204f24 := by
    rw [h.mem,read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact ret
  refine AvoidCert.issue (stamp _ _ SlotModel.NicAdmin.Strnlen.ip207000 rfl sameMx) h.pc ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (y.ea (.sib 7 (some 0) 0 .none) 4) 1
    rw [addr]
    exact name.sub 59 1 (by omega)
  · change SlotModel.SysTransition.History.Safe.Proof 7 ⟨y.pc + 4,y.regs,
      (cmpSpec (memLoad y.ram (y.ea (.sib 7 (some 0) 0 .none) 4) 8)
        ((0 : UInt8).toBitVec.signExtend 8)).store y.flags,y.ram⟩ _
    rw [addr,h.pc]
    refine AvoidCert.jcc (stamp _ _ SlotModel.RoleLoader.ip207004 rfl sameMx)
      0x207011 0x207006 (by decide +kernel) rfl (by decide) rfl ?_
    refine AvoidCert.atPc (pc := 0x207006) ?ip ?go
    case ip =>
      simp only [StatusFlags.ofRFLAGS_store]
      rw [show ((0 : UInt8).toBitVec.signExtend 8 : BitVec 8) = 0 from rfl,cmp8_zero,
        beq_eq_false_iff_ne.mpr byte]
      rfl
    case go =>
    slot_avoid_step (stamp _ _ SlotModel.RoleLoader.ip207006 rfl sameMx) with
      [h.idx,Direct.Form.inc_value]
    slot_avoid_step (stamp _ _ SlotModel.RoleLoader.ip207009 rfl sameMx) with [h.idx,h.bound]
    refine AvoidCert.jcc (stamp _ _ SlotModel.RoleLoader.ip20700c rfl sameMx)
      0x207000 0x20700e (by decide +kernel) rfl (by decide) rfl ?_
    refine AvoidCert.atPc (pc := 0x20700e) ?ip2 ?go2
    case ip2 =>
      simp only [StatusFlags.ofRFLAGS_store,neq_branch]
      all_goals decide
    case go2 =>
    slot_avoid_step (stamp _ _ SlotModel.NicAdmin.Strnlen.ip20700e rfl sameMx) with [h.bound]
    slot_avoid_step (stamp _ _ SlotModel.RoleLoader.ip207011 rfl sameMx) with [h.sp,saved]
    · slot_guard [h.sp]
    refine AvoidCert.retTo (stamp _ _ SlotModel.RoleLoader.ip207012 rfl sameMx)
      0x204f24 (by decide) rfl ?_ ?_ ?_
    all_goals try direct_normalize
    · slot_guard [h.sp]
    · simpa [h.sp] using word
    apply AvoidCert.done
    refine ⟨rfl,?_,?_,?_,h.mem⟩
    · simp [bump]
    · simp
    · intro u hu keep
      simp at keep
      by_cases b : u = 5
      · subst u
        simp [h.mem]
        exact word64_at _ _ _
      have := h.keep u hu (by simp [keep.1,keep.2,b])
      simp [Ne.symm keep.2,Ne.symm b]
      simpa [Vector.getElem_set,Ne.symm keep.1] using this

theorem strnlen_full (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123fea8) (bound : rs[6] = 60)
    (name : Inside Inputs rs[7] 60) (low : rs[7].toNat + 60 ≤ 0x1220000)
    (ret : memLoad m 0x123fea8 64 = 0x204f24)
    (nz : ∀ t, t < 60 → memLoad m (rs[7] + bump t) 8 ≠ 0) :
    SlotModel.SysTransition.History.Safe.Proof (6 + (5*59 + 8)) ⟨0x206ff0,rs,fl,m⟩
      (Done rs m 60) := by
  refine (start rs fl m sp bound).bind fun y h0 => ?_
  refine (AvoidCert.iterate (I := fun t y => Loop rs m t y) (limit := 59) (cost := 5)
    (fun hi h => h.step (by omega) name low (nz _ (by omega))) 59 (by omega) h0).bind
    fun y h => ?_
  exact h.last name low (nz 59 (by omega)) ret

end Kernel.Proofs.Direct.NicAdmin.Strnlen
