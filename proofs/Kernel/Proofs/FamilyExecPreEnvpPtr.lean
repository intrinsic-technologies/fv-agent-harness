import Kernel.Proofs.FamilyExecPreEnvp
import Kernel.Proofs.FamilyExecPreArgvStr

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip201b14
slot_rule ProcessRun.ExecPre.ip201b17
slot_rule ProcessRun.ExecPre.ip201b19
slot_rule ProcessRun.ExecPre.ip201b20
slot_rule ProcessRun.ExecPre.ip201b22
slot_rule ProcessRun.ExecPre.ip201b30
slot_rule ProcessRun.ExecPre.ip201b34
slot_rule ProcessRun.ExecPre.ip201b37
slot_rule ProcessRun.ExecPre.ip201b39
slot_rule ProcessRun.ExecPre.ip201b40
slot_rule ProcessRun.ExecPre.ip201b47
slot_rule ProcessRun.ExecPre.ip201b4b
slot_rule ProcessRun.ExecPre.ip201b4d
slot_rule ProcessRun.ExecPre.ip201b54
slot_rule ProcessRun.ExecPre.ip201b56
slot_rule ProcessRun.ExecPre.ip201b58
slot_rule ProcessRun.ExecPre.ip201b5a
slot_rule ProcessRun.ExecPre.ip201b5d
slot_rule ProcessRun.ExecPre.ip201b5f
slot_rule ProcessRun.ExecPre.ip201b66
slot_rule ProcessRun.ExecPre.ip201b6d
slot_rule ProcessRun.ExecPre.ip201b72
slot_rule ProcessRun.ExecPre.ip201b75
slot_rule ProcessRun.ExecPre.ip201b78
slot_rule ProcessRun.ExecPre.ip201bb0
slot_rule ProcessRun.ExecPre.ip201bb4
slot_rule ProcessRun.ExecPre.ip201bb6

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

structure EnvPtrReturned (rs : Direct.ProcessRun.Regs) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x201b14
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  envp : z.regs[13] = rs[1]
  slot : z.regs[12] = 0x123fec0
  index : z.regs[14] = BitVec.ofNat 64 (8*k)
  envpWord : memLoad z.ram 0x123fee0 64 = rs[1]

structure AtEnvStrCopy (rs : Direct.ProcessRun.Regs) (m : Ram) (k : Nat) (p : Addr)
    (z : View) : Prop where
  pc : z.pc = 0x205db0
  sp : z.regs[4] = 0x123fe98
  bp : z.regs[5] = 0x123ff10
  proc : z.regs[7] = rs[7]
  dst : z.regs[6] = memLoad m 0x210b18 64 + 0x210b20
  src : z.regs[2] = p
  room : z.regs[1] = 0x1000 - memLoad m 0x210b18 64
  bx : z.regs[3] = rs[7]
  slot : z.regs[12] = 0x123fec0
  count : z.regs[13] = (vecCount m).setWidth 64
  index : z.regs[14] = BitVec.ofNat 64 (8*k)
  ram : z.ram = memStore m 0x123fe98 (0x201b7d : Addr)

theorem envPtrFault {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View}
    (h : EnvPtrReturned rs k z) (nz : z.regs[0] ≠ 0) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 9 z (AtRefusal rs 0xfffffffffffffff2) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b14 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b17 rfl sameMx) 0x201b30
    0x201b19 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z'] at hz
    exact nz hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b19 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b20 rfl sameMx) with [sp]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b22 rfl sameMx) 0x201bb4
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb6 rfl sameMx) 0x201bd5
    0x201bb8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd5 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd8 rfl sameMx)
    0x201ace 0x201bde (by decide +kernel) rfl (by decide) rfl ?_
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

theorem envPtrEnd {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View}
    (h : EnvPtrReturned rs k z) (zero : z.regs[0] = 0) (null : memLoad z.ram 0x123fec0 64 = 0) :
    SysTransition.History.Safe.Proof 12 z (AtSource rs z.ram) := by
  have sp := h.sp
  have bp := h.bp
  have null' : memLoad z.ram (0x123fec0#64) 64 = 0 := null
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b14 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b17 rfl sameMx) 0x201b30
    0x201b19 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',zero] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b30 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b34 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b37 rfl sameMx) 0x201b58
    0x201b39 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',bp,null,null'] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b58 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b5a rfl sameMx) with
    [sp,Direct.Form.xor32X]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b5d rfl sameMx) 0x201bb4
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb6 rfl sameMx) 0x201bd5
    0x201bb8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd5 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd8 rfl sameMx)
    0x201ace 0x201bde (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,h.bx]

theorem envPtrStrCall {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} {p : Addr}
    (h : EnvPtrReturned rs k z) (zero : z.regs[0] = 0) (ptr : memLoad z.ram 0x123fec0 64 = p)
    (some : p ≠ 0) (room : (vecCount z.ram).toNat ≤ 31) :
    SysTransition.History.Safe.Proof 15 z (AtEnvStrCopy rs z.ram k p) := by
  have sp := h.sp
  have bp := h.bp
  have ptr' : memLoad z.ram (0x123fec0#64) 64 = p := ptr
  have room' : (memLoad z.ram (0x210b14#64) 32 + memLoad z.ram (0x210b10#64) 32).toNat ≤ 31 := room
  have cond : condHolds 6 (cmpSpec (memLoad z.ram (0x210b14#64) 32 + memLoad z.ram (0x210b10#64) 32)
      (31#32)) = true := by
    rw [PrepParams.cmp_jbe]
    simpa using room'
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b14 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b17 rfl sameMx) 0x201b30
    0x201b19 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',zero] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b30 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b34 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b37 rfl sameMx) 0x201b58
    0x201b39 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',bp,ptr,ptr'] at hz
    exact some hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b39 rfl sameMx) with
    [sp,Direct.Form.load32X,Direct.Form.zeroLoad,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b40 rfl sameMx) with
    [sp,Direct.Form.addLoad32X,Direct.Form.add_value,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b47 rfl sameMx) with
    [sp,Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,
      Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b4b rfl sameMx) 0x201b5f
    0x201b4d (by decide +kernel) rfl (by decide) rfl ?_
  split
  all_goals first
    | (exfalso
       rename_i hz
       simp only [StatusFlags.ofRFLAGS_store] at hz
       exact hz cond)
    | skip
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b5f rfl sameMx) with
    [sp,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b66 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b6d rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b72 rfl sameMx) with
    [sp,Direct.UserMap.sub64,Direct.Form.sub64,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b75 rfl sameMx) with [sp]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b78 rfl sameMx) 0x205db0
    0x201b7d (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · try simp only [sp]
    exact stack_ws _ (by decide) (by decide)
  · try simp only [sp]
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,h.bx,h.slot,h.index,ptr,ptr',vecCount]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
