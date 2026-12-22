import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsNames
import Kernel.Proofs.RamfsWorkNode

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x : View}

structure WorkWritten (x y : View) : Prop where
  pc : y.pc = 0x203a80
  ax : y.regs[0] = 0
  keep : KeepsRegs [0] x.regs y.regs
  mem : y.ram = workHeader x.ram

theorem workWrite (pc : x.pc = 0x203a39) (off : x.regs[13] = 0x6138)
    (base : x.regs[14] = 0x228c18) (num : memLoad x.ram 0x4292e0 64 = 4) :
    GuardCert 10 x (WorkWritten x) := by
  have cell : memLoad x.ram 0x4292e0#64 64 = 4#64 := num
  apply GuardCert.atPc pc
  journal_rf_work_number [base,cell]
  journal_rf_work_fields [off]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [Form.xor_self]
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [workHeader,off]

structure WorkPublished (x y : View) : Prop where
  pc : y.pc = 0x203ad7
  si : y.regs[6] = 2
  keep : KeepsRegs [0,6] x.regs y.regs
  mem : y.ram = workPublish x.ram

theorem workPublish_run (pc : x.pc = 0x203a94) (bp : x.regs[5] = 0x123ffd0)
    (bx : x.regs[3] = 3) (off : x.regs[13] = 0x6138) (found : x.regs[15] = 0)
    (saved : memLoad x.ram 0x123ffa0 64 = 2) :
    GuardCert 8 x (WorkPublished x) := by
  have cell : memLoad (memStore x.ram 0x228c44#64 0#8) 0x123ffa0#64 64 = 2#64 := by
    direct_readback [saved]
    exact saved
  apply GuardCert.atPc pc
  journal_rf_work_finish [off,bx]
  journal_rf_work_found [bx,found]
  have hit (af : Bool) : condHolds 4#4 (testSpec af 0#64 0#64) = true := rfl
  simp [hit]
  have ok (af : Bool) : condHolds 8#4 (testSpec af 3#64 3#64) = false := rfl
  journal_rf_work_next [bp,bx,cell,saved,ok]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [workPublish,ok]

end Kernel.Proofs.Direct.Ramfs
