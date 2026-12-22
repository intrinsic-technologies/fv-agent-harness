import Kernel.Proofs.FamilyExecPreArgv
import Kernel.Proofs.FamilyExecPreRefuse

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip201a05
slot_rule ProcessRun.ExecPre.ip201a08
slot_rule ProcessRun.ExecPre.ip201a0a
slot_rule ProcessRun.ExecPre.ip201a11
slot_rule ProcessRun.ExecPre.ip201a13
slot_rule ProcessRun.ExecPre.ip201a20
slot_rule ProcessRun.ExecPre.ip201a24
slot_rule ProcessRun.ExecPre.ip201a27
slot_rule ProcessRun.ExecPre.ip201a48
slot_rule ProcessRun.ExecPre.ip201a4a
slot_rule ProcessRun.ExecPre.ip201a4d
slot_rule ProcessRun.ExecPre.ip201aa4
slot_rule ProcessRun.ExecPre.ip201aa6
slot_rule ProcessRun.ExecPre.ip201ac0
slot_rule ProcessRun.ExecPre.ip201ac3
slot_rule ProcessRun.ExecPre.ip201ac5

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

structure PtrReturned (rs : Direct.ProcessRun.Regs) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x201a05
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  argv : z.regs[12] = rs[2]
  envp : z.regs[13] = rs[1]
  index : z.regs[14] = BitVec.ofNat 64 (8*k)

theorem test8_z (f : Bool) (v : BitVec 8) : condHolds 4 (testSpec f v v) = (v &&& v == 0) :=
  rfl

theorem test8_z4 (f : Bool) (v : BitVec 8) : condHolds 4#4 (testSpec f v v) = (v &&& v == 0) :=
  rfl

theorem ptrFault {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} (h : PtrReturned rs k z)
    (nz : z.regs[0] ≠ 0) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 9 z (AtRefusal rs 0xfffffffffffffff2) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a05 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a08 rfl sameMx) 0x201a20
    0x201a0a (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z'] at hz
    exact nz hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a0a rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a11 rfl sameMx) with [sp]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a13 rfl sameMx) 0x201aa4
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa6 rfl sameMx) 0x201ac0
    0x201aa8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac0 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac3 rfl sameMx) 0x201ace
    0x201ac5 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals (try simp [sp])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord

theorem ptrEnd {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} (h : PtrReturned rs k z)
    (zero : z.regs[0] = 0) (null : memLoad z.ram 0x123fec0 64 = 0) :
    SysTransition.History.Safe.Proof 13 z (AtEnvp rs z.ram) := by
  have sp := h.sp
  have bp := h.bp
  have null' : memLoad z.ram (0x123fec0#64) 64 = 0 := null
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a05 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a08 rfl sameMx) 0x201a20
    0x201a0a (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',zero] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a20 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a24 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a27 rfl sameMx) 0x201a48
    0x201a29 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',bp,null,null'] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a48 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a4a rfl sameMx) with
    [sp,Direct.Form.xor32X]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a4d rfl sameMx) 0x201aa4
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa6 rfl sameMx) 0x201ac0
    0x201aa8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac0 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac3 rfl sameMx) 0x201ace
    0x201ac5 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac5 rfl sameMx) 0x201ae8
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,h.bx,h.envp]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
