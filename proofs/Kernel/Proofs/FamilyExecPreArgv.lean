import Kernel.Proofs.FamilyExecPreDispatch
import Kernel.Proofs.FamilyPathsResolveSites

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip2019db
slot_rule ProcessRun.ExecPre.ip2019de
slot_rule ProcessRun.ExecPre.ip2019e2
slot_rule ProcessRun.ExecPre.ip2019e8
slot_rule ProcessRun.ExecPre.ip2019eb
slot_rule ProcessRun.ExecPre.ip2019f0
slot_rule ProcessRun.ExecPre.ip2019f4
slot_rule ProcessRun.ExecPre.ip2019f9
slot_rule ProcessRun.ExecPre.ip2019fc
slot_rule ProcessRun.ExecPre.ip201a00
slot_rule ProcessRun.ExecPre.ip201ae0
slot_rule ProcessRun.ExecPre.ip201ae3
slot_rule ProcessRun.ExecPre.ip201ae6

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

structure AtEnvp (rs : Direct.ProcessRun.Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x201ae8
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  envp : z.regs[13] = rs[1]
  r15 : z.regs[15] = 0
  ram : z.ram = m

structure AtLoop (rs : Direct.ProcessRun.Regs) (m : Ram) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x2019f0
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  argv : z.regs[12] = rs[2]
  index : z.regs[14] = BitVec.ofNat 64 (8*k)
  ram : z.ram = m

structure AtPtrCopy (rs : Direct.ProcessRun.Regs) (m : Ram) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x205970
  sp : z.regs[4] = 0x123fe98
  bp : z.regs[5] = 0x123ff10
  proc : z.regs[7] = rs[7]
  dst : z.regs[6] = 0x123fec0
  src : z.regs[2] = rs[2] + BitVec.ofNat 64 (8*k)
  len : z.regs[1] = 8
  bx : z.regs[3] = rs[7]
  argv : z.regs[12] = rs[2]
  index : z.regs[14] = BitVec.ofNat 64 (8*k)
  ram : z.ram = memStore m 0x123fe98 (0x201a05 : Addr)

theorem argvNull {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View} (h : AtArgv rs m z)
    (null : rs[2] = 0) :
    SysTransition.History.Safe.Proof 6 z
      (AtEnvp rs (memStore (resetArgs m) 0x123fee0 rs[1])) := by
  have sp := h.sp
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019db rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019de rfl sameMx) with [sp,bp]
  · slot_guard [sp,bp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019e2 rfl sameMx)
    0x201ae0 0x2019e8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',h.argv,null] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ae0 rfl sameMx) with
    [sp,Direct.Form.xor32X]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ae3 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ae6 rfl sameMx) 0x201ace
    0x201ae8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,h.bx,h.envp,h.ram]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
