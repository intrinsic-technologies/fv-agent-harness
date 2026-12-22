import Kernel.Proofs.FamilyPathsMkdirParent

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x : View}

def nextInode (m : Ram) : Addr := memLoad m 0x4292e0 64

theorem cmpRipQword {here next addr value : Addr} {disp : BitVec 32} {imm : BitVec 8}
    {cost : Nat} {Q : View → Prop}
    (site : Registry.PC.Site Registry.PC.Mx.Fixed here (Direct.Form.cmpMem8 0x48 (.rip disp) imm))
    (pc : x.pc = here) (fall : here + 8 = next) (ea : next + disp.signExtend 64 = addr)
    (num : imm.signExtend 64 = value) (read : Inside Inputs addr 8)
    (cont : Registry.PC.Journal.Cert cost
      ⟨next,x.regs,(cmpSpec (memLoad x.ram addr 64) value).store x.flags,x.ram⟩ Q) :
    Registry.PC.Journal.Cert (cost+1) x Q := by
  refine AvoidCert.issue site pc ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc + 8 + disp.signExtend 64) 8
    rw [pc,fall,ea]
    exact read
  change Registry.PC.Journal.Cert cost ⟨x.pc+8,x.regs,(cmpSpec
    (memLoad x.ram (x.pc + 8 + disp.signExtend 64) 64) (imm.signExtend 64)).store x.flags,x.ram⟩ Q
  rw [pc,fall,ea,num]
  exact cont

theorem mkdirLimit (pc : x.pc = 0x2046a0) :
    Registry.PC.Journal.Cert 3 x (fun y =>
      y.pc = (if nextInode x.ram = 0xffffffffffffffff then 0x2047ae else 0x2046b5) ∧
      y.regs[1] = 0xffffffffffffffe4 ∧ KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip2046a0 rfl unchanged) with []
  refine cmpRipQword (mark _ _ ip2046a7 rfl unchanged) rfl (next := 0x2046af)
    (addr := 0x4292e0) (value := 0xffffffffffffffff) rfl
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · slot_guard []
  refine AvoidCert.jcc32 (mark _ _ ip2046af rfl unchanged) 0x2047ae 0x2046b5
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,by simp,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
    rfl
  · intro j hj free
    have ne : 1 ≠ j := fun e => free (by simp [e])
    simp [ne]

def mkdirCode (v : Addr) : Addr := v.sshiftRight 63 &&& v

theorem mkdirCode_nonblocking (v : Addr) : mkdirCode v ≠ 0x4000000000000000 := by
  unfold mkdirCode
  bv_kernel

theorem mkdirFinish (pc : x.pc = 0x2047ae) :
    Registry.PC.Journal.Cert 4 x (fun y => y.pc = 0x20462d ∧ y.regs[4] = x.regs[4] ∧
      y.regs[0] = mkdirCode x.regs[1] ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip2047ae rfl unchanged) with []
  jstep (mark _ _ ip2047b1 rfl unchanged) with
    [Direct.Form.sar64,Direct.UserMap.sar64,Direct.UserMap.sar_value]
  jstep (mark _ _ ip2047b5 rfl unchanged) with
    [Direct.Form.and64,Direct.Form.regLogic,Direct.UserMap.and_value]
  refine AvoidCert.jump (mark _ _ ip2047b8 rfl unchanged) 0x20462d
    (by decide +kernel) (by decide) rfl (.done ⟨rfl,by simp,?_,rfl⟩)
  simp [mkdirCode]

theorem mkdirFull (pc : x.pc = 0x204796) :
    Registry.PC.Journal.Cert 2 x (fun y => y.pc = 0x2047ae ∧ y.regs[4] = x.regs[4] ∧
      y.regs[1] = 0xffffffffffffffe4 ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (mark _ _ ip204796 rfl unchanged) with []
  refine AvoidCert.jump (mark _ _ ip20479d rfl unchanged) 0x2047ae
    (by decide) (by decide) rfl (.done ⟨rfl,by simp,by simp,rfl⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
