import Kernel.Proofs.ColdGuardSlotRules
import Kernel.Proofs.SlotLocate

namespace Kernel.Proofs.Direct.ColdGuard.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotInit hiding locate
open NicExec (GuardCert)
open SlotMap (table cell link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem locate {s : Fin 16} {x : View} (pc : x.pc = 0x205100)
    (base : x.regs[3] = c6iMetalLayout.slotPml4 s) (sp : x.regs[4] = 0x123ffa0)
    (src : Source x.ram) : GuardCert 27 x (Located s x) := by
  have h0 := high s (p := 0) (by decide)
  have h1 := high s (p := 1) (by decide)
  have h2 := high s (p := 2) (by decide)
  simp [table] at h0 h1 h2
  have root : memLoad x.ram 0x20d010#64 64 = 0x1a00000#64 := src.base.read
  apply GuardCert.atPc pc
  guard_step ip205100 with []
  guard_step ip205103 with [base,h0,h1,test_z,shr_z]
  guard_step ip205107 with [base,h0,h1,test_z,shr_z]
  guard_step ip205111 with [base,h0,h1,test_z,shr_z]
  guard_step ip205115 with [base,h0,h1,test_z,shr_z]
  guard_step ip205118 with [base,h0,h1,test_z,shr_z]
  guard_step ip20511c with [base,h0,h1,test_z,shr_z]
  guard_step ip205123 with []
  guard_step ip205126 with [base,h0,h1,test_z,shr_z]
  guard_step ip20512a with [base,h0,h1,test_z,shr_z]
  guard_step ip205132 with [base,h0,h1,test_z,shr_z]
  guard_step ip205136 with [base,h2,shr_z]
  guard_step ip20513d with []
  guard_step ip205140 with [base,h2,shr_z]
  guard_step ip205144 with [base,h2,shr_z]
  guard_step ip20514c with [base,h2,shr_z]
  refine GuardCert.load64Rip ip205150 0x20d010 0x205157 (by decide +kernel) (by decide)
    rfl (by direct_bounds) ?_
  direct_wide
  guard_step ip205157 with []
  guard_step ip20515a with [root,shr_z,test_z]
  guard_step ip20515e with [root,shr_z,test_z]
  guard_step ip205162 with [root,shr_z,test_z]
  guard_step ip205165 with [root,shr_z,test_z]
  guard_step ip205169 with [root,shr_z,test_z]
  guard_step ip205170 with []
  guard_step ip205173 with [root,shr_z,test_z]
  guard_step ip205177 with [root,shr_z,test_z]
  guard_step ip20517f with [root,shr_z,test_z]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals first | (slot_keeps; done) | (exact ⟨_,rfl⟩) | simp [base,table,sp]

end Kernel.Proofs.Direct.ColdGuard.SlotInit
