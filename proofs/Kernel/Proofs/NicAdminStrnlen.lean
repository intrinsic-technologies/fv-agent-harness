import Kernel.Proofs.NicAdminDirDenied
import Kernel.Proofs.RoleLoaderLengthSites
import Kernel.Proofs.ProcRecoveryMagic
import Kernel.Proofs.LoaderBoundaryColdMiddle

namespace Kernel.Proofs.Direct.NicAdmin.Strnlen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip207000 : Site 0x207000 (ProcRecovery.Magic.cmpByte (.sib 7 (some 0) 0 .none) 0) :=
  ⟨ProcRecovery.Magic.cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcRecovery.Magic.cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Strnlen

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcRecovery.Magic.cmpByte_ok
slot_rule NicAdmin.Strnlen.ip207000
slot_rule RoleLoader.ip206ff0
slot_rule RoleLoader.ip206ff1
slot_rule RoleLoader.ip206ff4
slot_rule RoleLoader.ip206ff6
slot_rule RoleLoader.ip206ff9
slot_rule RoleLoader.ip206ffb
slot_rule RoleLoader.ip207004
slot_rule RoleLoader.ip207006
slot_rule RoleLoader.ip207009
slot_rule RoleLoader.ip20700c
slot_rule RoleLoader.ip207011
slot_rule RoleLoader.ip207012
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

structure Loop (rs : Direct.ProcessRun.Regs) (m : Ram) (t : Nat) (y : View) : Prop where
  pc : y.pc = 0x207000
  idx : y.regs[0] = bump t
  bound : y.regs[6] = 60
  src : y.regs[7] = rs[7]
  sp : y.regs[4] = 0x123fea0
  bp : y.regs[5] = 0x123fea0
  keep : KeepsRegs [0,4,5] rs y.regs
  mem : y.ram = memStore m 0x123fea0 rs[5]

theorem start (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123fea8) (bound : rs[6] = 60) :
    SlotModel.SysTransition.History.Safe.Proof 6 ⟨0x206ff0,rs,fl,m⟩ (Loop rs m 0) := by
  slot_avoid_step (stamp _ _ SlotModel.RoleLoader.ip206ff0 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SlotModel.SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.RoleLoader.ip206ff1 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.RoleLoader.ip206ff4 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.RoleLoader.ip206ff6 rfl sameMx) with [sp,bound,Direct.Form.test_equal]
  refine AvoidCert.jcc (stamp _ _ SlotModel.RoleLoader.ip206ff9 rfl sameMx)
    0x207011 0x206ffb (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x206ffb) ?ip ?go
  case ip =>
    simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal]
    all_goals decide
  case go =>
  slot_avoid_step (stamp _ _ SlotModel.RoleLoader.ip206ffb rfl sameMx) with [sp,bound]
  all_goals try direct_normalize
  apply AvoidCert.done
  exact ⟨by simp,by simp [bump],by simp [bound],by simp,by simp,by simp,
    by intro t ht keep; simp at keep; simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2],
    by simp⟩

theorem cmp8_zero (v : BitVec 8) : condHolds 4 (cmpSpec v 0) = (v == 0) := by
  change (v - 0#8 == 0) = _
  rw [BitVec.sub_zero]

theorem byte_kept (m : Ram) (v : Addr) {a : Addr} (low : a.toNat + 1 ≤ 0x1220000) :
    memLoad (memStore m 0x123fea0 v) a 8 = memLoad m a 8 := by
  apply read_past
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

theorem Loop.step {rs : Direct.ProcessRun.Regs} {m : Ram} {t : Nat} {y : View}
    (h : Loop rs m t y) (more : t + 1 < 60)
    (name : Inside Inputs rs[7] 60) (low : rs[7].toNat + 60 ≤ 0x1220000)
    (nz : memLoad m (rs[7] + bump t) 8 ≠ 0) :
    SlotModel.SysTransition.History.Safe.Proof 5 y (Loop rs m (t+1)) := by
  have addr : y.ea (.sib 7 (some 0) 0 .none) 4 = rs[7] + bump t := by
    simp [View.ea,View.reg,Disp.value,h.idx,h.src]
  have at_t : (rs[7] + bump t).toNat = rs[7].toNat + t := by
    rw [bump,addr_sum _ _ (by omega)]
  have byte : memLoad y.ram (rs[7] + bump t) 8 ≠ 0 := by
    rw [h.mem,byte_kept _ _ (by omega)]
    exact nz
  refine AvoidCert.issue (stamp _ _ SlotModel.NicAdmin.Strnlen.ip207000 rfl sameMx) h.pc ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (y.ea (.sib 7 (some 0) 0 .none) 4) 1
    rw [addr]
    exact name.sub t 1 (by omega)
  · change SlotModel.SysTransition.History.Safe.Proof 4 ⟨y.pc + 4,y.regs,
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
    have ne : (60 : Addr) ≠ bump t + 1 := by
      intro eq
      have num := congrArg BitVec.toNat eq
      rw [bump,BitVec.toNat_add,addr_nat (n := t) (by omega)] at num
      simp only [BitVec.reduceToNat] at num
      omega
    refine AvoidCert.atPc (pc := 0x207000) ?ip2 ?go2
    case ip2 =>
      simp only [StatusFlags.ofRFLAGS_store,neq_branch]
      simp
      exact ne
    case go2 =>
    apply AvoidCert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,h.mem⟩
    · simp [bump,BitVec.ofNat_add]
    · simp [h.bound]
    · simp [h.src]
    · simp [h.sp]
    · simp [h.bp]
    · intro u hu keep
      simp at keep
      have := h.keep u hu (by simp [keep.1,keep.2.1,keep.2.2])
      simp [Ne.symm keep.1,this]

structure Done (rs : Direct.ProcessRun.Regs) (m : Ram) (L : Nat) (v : View) : Prop where
  pc : v.pc = 0x204f24
  len : v.regs[0] = bump L
  sp : v.regs[4] = 0x123feb0
  keep : KeepsRegs [0,4] rs v.regs
  mem : v.ram = memStore m 0x123fea0 rs[5]

theorem Loop.found {rs : Direct.ProcessRun.Regs} {m : Ram} {t : Nat} {y : View}
    (h : Loop rs m t y) (lt : t < 60)
    (name : Inside Inputs rs[7] 60) (low : rs[7].toNat + 60 ≤ 0x1220000)
    (zero : memLoad m (rs[7] + bump t) 8 = 0)
    (ret : memLoad m 0x123fea8 64 = 0x204f24) :
    SlotModel.SysTransition.History.Safe.Proof 4 y (Done rs m t) := by
  have addr : y.ea (.sib 7 (some 0) 0 .none) 4 = rs[7] + bump t := by
    simp [View.ea,View.reg,Disp.value,h.idx,h.src]
  have at_t : (rs[7] + bump t).toNat = rs[7].toNat + t := by
    rw [bump,addr_sum _ _ (by omega)]
  have byte : memLoad y.ram (rs[7] + bump t) 8 = 0 := by
    rw [h.mem,byte_kept _ _ (by omega)]
    exact zero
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
    exact name.sub t 1 (by omega)
  · change SlotModel.SysTransition.History.Safe.Proof 3 ⟨y.pc + 4,y.regs,
      (cmpSpec (memLoad y.ram (y.ea (.sib 7 (some 0) 0 .none) 4) 8)
        ((0 : UInt8).toBitVec.signExtend 8)).store y.flags,y.ram⟩ _
    rw [addr,h.pc]
    refine AvoidCert.jcc (stamp _ _ SlotModel.RoleLoader.ip207004 rfl sameMx)
      0x207011 0x207006 (by decide +kernel) rfl (by decide) rfl ?_
    refine AvoidCert.atPc (pc := 0x207011) ?ip ?go
    case ip =>
      simp only [StatusFlags.ofRFLAGS_store]
      rw [show ((0 : UInt8).toBitVec.signExtend 8 : BitVec 8) = 0 from rfl,cmp8_zero,byte]
      rfl
    case go =>
    slot_avoid_step (stamp _ _ SlotModel.RoleLoader.ip207011 rfl sameMx) with [h.sp,saved]
    · slot_guard [h.sp]
    refine AvoidCert.retTo (stamp _ _ SlotModel.RoleLoader.ip207012 rfl sameMx)
      0x204f24 (by decide) rfl ?_ ?_ ?_
    all_goals try direct_normalize
    · slot_guard [h.sp]
    · simpa [h.sp] using word
    apply AvoidCert.done
    refine ⟨rfl,?_,?_,?_,h.mem⟩
    · simp [h.idx]
    · simp
    · intro u hu keep
      simp at keep
      by_cases b : u = 5
      · subst u
        simp [h.mem]
        exact word64_at _ _ _
      have := h.keep u hu (by simp [keep.1,keep.2,b])
      simp [Ne.symm keep.2,Ne.symm b,this]

theorem strnlen_short (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123fea8) (bound : rs[6] = 60)
    (name : Inside Inputs rs[7] 60) (low : rs[7].toNat + 60 ≤ 0x1220000)
    (ret : memLoad m 0x123fea8 64 = 0x204f24)
    (L : Nat) (lt : L < 60) (nz : ∀ t, t < L → memLoad m (rs[7] + bump t) 8 ≠ 0)
    (zero : memLoad m (rs[7] + bump L) 8 = 0) :
    SlotModel.SysTransition.History.Safe.Proof (6 + (5*L + 4)) ⟨0x206ff0,rs,fl,m⟩
      (Done rs m L) := by
  refine (start rs fl m sp bound).bind fun y h0 => ?_
  refine (AvoidCert.iterate (I := fun t y => Loop rs m t y) (limit := L) (cost := 5)
    (fun hi h => h.step (by omega) name low (nz _ hi)) L (by omega) h0).bind fun y h => ?_
  exact h.found lt name low zero ret

end Kernel.Proofs.Direct.NicAdmin.Strnlen
