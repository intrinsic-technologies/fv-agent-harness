import Kernel.Proofs.FamilyExecPreEnvp

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip201bde
slot_rule ProcessRun.ExecPre.ip201be5
slot_rule ProcessRun.ExecPre.ip201be8
slot_rule ProcessRun.ExecPre.ip201beb
slot_rule ProcessRun.ExecPre.ip201bf3
slot_rule ProcessRun.ExecPre.ip201bfa
slot_rule ProcessRun.ExecPre.ip201c01
slot_rule ProcessRun.ExecPre.ip201c05
slot_rule ProcessRun.ExecPre.ip201c09
slot_rule ProcessRun.ExecPre.ip201c0d

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem inode_mul {n : Nat} (small : n < 256) :
    (BitVec.ofNat 32 n).setWidth 64 * 0x2068#64 = BitVec.ofNat 64 (0x2068*n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : n % 4294967296 = n := Nat.mod_eq_of_lt (by omega)
  have h2 : n * 8296 % 18446744073709551616 = n * 8296 := Nat.mod_eq_of_lt (by omega)
  have h3 : 8296 * n % 18446744073709551616 = 8296 * n := Nat.mod_eq_of_lt (by omega)
  simp [BitVec.toNat_mul, BitVec.toNat_setWidth, h1, h2, h3] <;> omega

theorem inode_addr {n : Nat} (small : n < 256) :
    (BitVec.ofNat 64 (0x2068*n) + 0x222ae8#64).toNat = 0x2068*n + 0x222ae8 := by
  rw [BitVec.add_comm]
  simp [BitVec.toNat_add]
  omega

theorem inode_past {m : Ram} {k n : Nat} (small : n < 256) (a : Addr) (v : BitVec k)
    (lo : 0x428000 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 0x1240000) :
    memLoad (memStore m a v) (BitVec.ofNat 64 (0x2068*n) + 0x222ae8#64) 64 =
      memLoad m (BitVec.ofNat 64 (0x2068*n) + 0x222ae8#64) 64 := by
  have ad := inode_addr small
  exact memLoad_memStore_of_rangeApart m a _ v 64
    (RangeApart.of_toNat (by omega) (by omega) (Or.inr (by omega)))

structure AtValidate (rs : Direct.ProcessRun.Regs) (m : Ram) (n : Nat) (z : View) : Prop where
  pc : z.pc = 0x205f00
  sp : z.regs[4] = 0x123fe98
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  r15 : z.regs[15] = 0
  src : z.regs[7] = 0x123fec0
  info : z.regs[6] = 0x123fea8
  kind : memLoad z.ram 0x123fec0 32 = 1
  inode : memLoad z.ram 0x123fec4 32 = BitVec.ofNat 32 n
  off : memLoad z.ram 0x123fec8 64 = 0
  data : memLoad z.ram 0x123fed0 64 = memLoad m (BitVec.ofNat 64 (0x2068*n) + 0x222ae8) 64
  ret : memLoad z.ram 0x123fe98 64 = 0x201c12
  frame : Frame (fun q => ¬ Window 0x123fe98 0x40 q) m z.ram

theorem sourceCall {rs : Direct.ProcessRun.Regs} {m : Ram} {n : Nat} {z : View}
    (h : AtSource rs m z) (ino : memLoad m 0x123fedc 32 = BitVec.ofNat 32 n)
    (small : n < 256) :
    SysTransition.History.Safe.Proof 10 z (AtValidate rs m n) := by
  have sp := h.sp
  have bp := h.bp
  have hm := h.ram
  subst hm
  have ino' : memLoad (memStore z.ram (0x123fec0#64) (1#32)) (0x123fedc#64) 32 =
      BitVec.ofNat 32 n := by
    (direct_readback [sp]) <;> exact ino
  have mul := inode_mul small
  have ad := inode_addr small
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bde rfl sameMx) with
    [sp,bp,BitVec.reduceAdd,SlotModel.Form.legacyStoreImm32,Direct.Form.legacyStoreImm32]
  all_goals try (first | slot_guard [sp,bp] |
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide))
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201be5 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd,ino']
  all_goals try (first | slot_guard [sp,bp])
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201be8 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  all_goals try (first | slot_guard [sp,bp] |
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide))
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201beb rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  all_goals try (first | slot_guard [sp,bp] |
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide))
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bf3 rfl sameMx) with
    [sp,Direct.Form.mulImm32,Direct.Form.mul_value,mul]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bfa rfl sameMx) with [sp]
  all_goals try (first | slot_guard [sp])
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c01 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  all_goals try (first | slot_guard [sp,bp] |
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide))
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c05 rfl sameMx) with [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c09 rfl sameMx) with [sp,bp]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c0d rfl sameMx) 0x205f00
    0x201c12 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · try simp only [sp]
    exact stack_ws _ (by decide) (by decide)
  · try simp only [sp]
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [sp,bp,h.bx,h.r15]
  all_goals try direct_readback [sp]
  all_goals try (direct_frame [sp])
  all_goals (repeat rw [inode_past small])
  all_goals decide

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
