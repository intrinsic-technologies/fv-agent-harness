import Kernel.Proofs.FamilyExecPreArgvPtr
import Kernel.Proofs.FamilyExecPreForms
import Kernel.Proofs.FamilyVectorIOSlotSites

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule Form.addLoad32X_ok
slot_rule ProcessRun.ExecPre.ip201a29
slot_rule ProcessRun.ExecPre.ip201a30
slot_rule ProcessRun.ExecPre.ip201a37
slot_rule ProcessRun.ExecPre.ip201a3b
slot_rule ProcessRun.ExecPre.ip201a3d
slot_rule ProcessRun.ExecPre.ip201a44
slot_rule ProcessRun.ExecPre.ip201a46
slot_rule ProcessRun.ExecPre.ip201a4f
slot_rule ProcessRun.ExecPre.ip201a56
slot_rule ProcessRun.ExecPre.ip201a5d
slot_rule Form.sub64_ok
slot_rule ProcessRun.ExecPre.ip201a62
slot_rule ProcessRun.ExecPre.ip201a65
slot_rule ProcessRun.ExecPre.ip201a68
slot_rule ProcessRun.ExecPre.ip201aa0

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

def vecCount (m : Ram) : BitVec 32 := memLoad m 0x210b14 32 + memLoad m 0x210b10 32

structure AtStrCopy (rs : Direct.ProcessRun.Regs) (m : Ram) (k : Nat) (p : Addr)
    (z : View) : Prop where
  pc : z.pc = 0x205db0
  sp : z.regs[4] = 0x123fe98
  bp : z.regs[5] = 0x123ff10
  proc : z.regs[7] = rs[7]
  dst : z.regs[6] = memLoad m 0x210b18 64 + 0x210b20
  src : z.regs[2] = p
  room : z.regs[1] = 0x1000 - memLoad m 0x210b18 64
  bx : z.regs[3] = rs[7]
  argv : z.regs[12] = rs[2]
  count : z.regs[13] = (vecCount m).setWidth 64
  index : z.regs[14] = BitVec.ofNat 64 (8*k)
  ram : z.ram = memStore m 0x123fe98 (0x201a6d : Addr)

theorem ptrStrCall {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} {p : Addr}
    (h : PtrReturned rs k z) (zero : z.regs[0] = 0) (ptr : memLoad z.ram 0x123fec0 64 = p)
    (some : p ≠ 0) (room : (vecCount z.ram).toNat ≤ 31) :
    SysTransition.History.Safe.Proof 15 z (AtStrCopy rs z.ram k p) := by
  have sp := h.sp
  have bp := h.bp
  have ptr' : memLoad z.ram (0x123fec0#64) 64 = p := ptr
  have room' : (memLoad z.ram (0x210b14#64) 32 + memLoad z.ram (0x210b10#64) 32).toNat ≤ 31 := room
  have cond : condHolds 6 (cmpSpec (memLoad z.ram (0x210b14#64) 32 + memLoad z.ram (0x210b10#64) 32)
      (31#32)) = true := by
    rw [PrepParams.cmp_jbe]
    simpa using room'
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
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',bp,ptr,ptr'] at hz
    exact some hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a29 rfl sameMx) with
    [sp,Direct.Form.load32X,Direct.Form.zeroLoad,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a30 rfl sameMx) with
    [sp,Direct.Form.addLoad32X,Direct.Form.add_value,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a37 rfl sameMx) with
    [sp,Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,
      Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a3b rfl sameMx) 0x201a4f
    0x201a3d (by decide +kernel) rfl (by decide) rfl ?_
  split
  all_goals first
    | (exfalso
       rename_i hz
       simp only [StatusFlags.ofRFLAGS_store] at hz
       exact hz cond)
    | skip
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a4f rfl sameMx) with
    [sp,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a56 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a5d rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a62 rfl sameMx) with
    [sp,Direct.UserMap.sub64,Direct.Form.sub64,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a65 rfl sameMx) with [sp]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a68 rfl sameMx) 0x205db0
    0x201a6d (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · try simp only [sp]
    exact stack_ws _ (by decide) (by decide)
  · try simp only [sp]
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,h.bx,h.argv,h.index,ptr,ptr',vecCount]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
