import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsSites

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 460000

variable {x : View}

theorem counterNotEqual {pc ip dest fall a v : Addr} {disp d : BitVec 32} {imm : BitVec 8}
    (site : Site pc (Form.cmpMem8 0x48 (.rip disp) imm))
    (branch : Site ip (Form.jcc32 4 d)) (atPc : x.pc = pc)
    (rip : pc + 8 + disp.signExtend 64 = a) (step : pc + 8 = ip)
    (hd : ip + 6 + d.signExtend 64 = dest) (hf : ip + 6 = fall) (low : dest.toNat < 2^30)
    (guard : Inside Inputs a 8) (num : memLoad x.ram a 64 = v)
    (test : condHolds 4 (cmpSpec v (imm.signExtend 64)) = false) :
    GuardCert 2 x (fun y => y.pc = fall ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  refine .issue site atPc ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc + 8 + disp.signExtend 64) 8
    rw [atPc,rip]
    exact guard
  · change GuardCert 1 ⟨x.pc+8,x.regs,(cmpSpec
      (memLoad x.ram (x.pc + 8 + disp.signExtend 64) 64) (imm.signExtend 64)).store x.flags,x.ram⟩ _
    rw [atPc,rip,step,num]
    refine GuardCert.jcc32 branch dest fall hd hf low rfl ?_
    apply GuardCert.done
    refine ⟨?_,rfl,rfl⟩
    change (if condHolds 4 (StatusFlags.ofRFLAGS
        ((cmpSpec v (imm.signExtend 64)).store x.flags)) then dest else fall) = fall
    rw [StatusFlags.ofRFLAGS_store,test]
    rfl

end Kernel.Proofs.Direct.Ramfs
