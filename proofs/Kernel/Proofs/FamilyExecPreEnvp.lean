import Kernel.Proofs.FamilyExecPreArgv

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip201ae8
slot_rule ProcessRun.ExecPre.ip201aeb
slot_rule ProcessRun.ExecPre.ip201af1
slot_rule ProcessRun.ExecPre.ip201af4
slot_rule ProcessRun.ExecPre.ip201af8
slot_rule ProcessRun.ExecPre.ip201b00
slot_rule ProcessRun.ExecPre.ip201b04
slot_rule ProcessRun.ExecPre.ip201b09
slot_rule ProcessRun.ExecPre.ip201b0c
slot_rule ProcessRun.ExecPre.ip201b0f
slot_rule ProcessRun.ExecPre.ip201bd2
slot_rule ProcessRun.ExecPre.ip201bd5
slot_rule ProcessRun.ExecPre.ip201bd8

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

structure AtSource (rs : Direct.ProcessRun.Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x201bde
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  r15 : z.regs[15] = 0
  ram : z.ram = m

structure AtEnvLoop (rs : Direct.ProcessRun.Regs) (m : Ram) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x201b00
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  envp : z.regs[13] = rs[1]
  slot : z.regs[12] = 0x123fec0
  index : z.regs[14] = BitVec.ofNat 64 (8*k)
  ram : z.ram = m

structure AtEnvPtrCopy (rs : Direct.ProcessRun.Regs) (m : Ram) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x205970
  sp : z.regs[4] = 0x123fe98
  bp : z.regs[5] = 0x123ff10
  proc : z.regs[7] = rs[7]
  dst : z.regs[6] = 0x123fec0
  src : z.regs[2] = rs[1] + BitVec.ofNat 64 (8*k)
  len : z.regs[1] = 8
  bx : z.regs[3] = rs[7]
  envp : z.regs[13] = rs[1]
  slot : z.regs[12] = 0x123fec0
  index : z.regs[14] = BitVec.ofNat 64 (8*k)
  ram : z.ram = memStore m 0x123fe98 (0x201b14 : Addr)

theorem envpNull {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View} (h : AtEnvp rs m z)
    (null : rs[1] = 0) :
    SysTransition.History.Safe.Proof 5 z (AtSource rs m) := by
  have sp := h.sp
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ae8 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aeb rfl sameMx)
    0x201bd2 0x201af1 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',h.envp,null] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd2 rfl sameMx) with
    [sp,Direct.Form.xor32X]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd5 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd8 rfl sameMx)
    0x201ace 0x201bde (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,h.bx,h.ram]

theorem envpStart {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View} (h : AtEnvp rs m z)
    (some : rs[1] ≠ 0) :
    SysTransition.History.Safe.Proof 5 z (AtEnvLoop rs m 0) := by
  have sp := h.sp
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ae8 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aeb rfl sameMx)
    0x201bd2 0x201af1 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',h.envp] at hz
    exact some hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201af1 rfl sameMx) with
    [sp,Direct.Form.xor32X]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201af4 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201af8 rfl sameMx) with
    [sp,Direct.Form.nop]
  all_goals try (first | trivial | (simp [Direct.Form.nop]) | slot_guard [sp])
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,h.bx,h.envp,h.ram]

theorem envLoopCall {rs : Direct.ProcessRun.Regs} {m : Ram} {k : Nat} {z : View}
    (h : AtEnvLoop rs m k z) :
    SysTransition.History.Safe.Proof 5 z (AtEnvPtrCopy rs m k) := by
  have sp := h.sp
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b00 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b04 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b09 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b0c rfl sameMx) with [sp]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b0f rfl sameMx) 0x205970
    0x201b14 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · try simp only [sp]
    exact stack_ws _ (by decide) (by decide)
  · try simp only [sp]
    exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [sp,bp,h.bx,h.envp,h.slot,h.index,h.ram]
  all_goals exact BitVec.add_comm _ _

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
