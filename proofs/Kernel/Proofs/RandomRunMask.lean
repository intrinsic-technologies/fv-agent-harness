import Kernel.Proofs.RandomRunByteSites
import Kernel.Proofs.RandomRunRotate
import Kernel.Proofs.PrepMapExtra
import X86Proofs.Instructions.And.Generated.R8Imm8.Step

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

irq_rule X86Proofs.and_r8_imm8_step

def andCL : Form where
  bytes := [0x80,0xe1,0x18]
  book := record 3 (.bits 1) (fun _ => false)
  guard := noGuard
  eval x q :=
    let out := andSpec (oracleBit q.oracle) (x.regs[1].setWidth 8) 24
    ⟨x.pc+3,x.put 1 (mergeGPR 8 out.1 x.regs[1]),out.2.store x.flags,.none⟩

theorem andCL_ok : Verified andCL := by
  intro inst _ _ s h _ hc _
  have step := IRQ.Library.X86Proofs.and_r8_imm8_step s h.armed 0xe1 24 rfl rfl
    (by decide) (encodedAt h hc) hc.low
  let out := fun t : BusCpu => andSpec (oracleBit t.oracle)
    ((Operand.reg 1 : Operand 8).read t) 24
  exact ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 3 1 out 1
    (BitVec.add s.RIP 3#64),advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

theorem ip206c52 : Site 0x206c52 (PrepMap.and32Imm8 0xe1 0xfc) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip206c5b : Site 0x206c5b andCL :=
  ⟨andCL_ok,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip206c71 : Site 0x206c71 (PrepMap.add32Imm8 0xc0 8) :=
  ⟨PrepMap.add32Imm8_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.RandomRun
