import Kernel.Proofs.RoleLoaderJournalFx
import Kernel.Proofs.RoleLoaderTfClear
import Kernel.Proofs.RoleLoaderTfSites

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {x y z a : View} {r : Role} {entry sp endVa s : Addr}

theorem tf_status (pc : x.pc = 0x20195e) (ok : x.regs[0] = 0)
    (regs : StackRegs i 0x123fef0 x) (info : memLoad x.ram 0x123ff08 64 = 0x123ff50) :
    GuardCert 7 x (fun y => y.pc = 0x2017b4 ∧ StackRegs i 0x123fef0 y ∧
      y.regs[15] = 0x123ff50 ∧ y.ram = x.ram) := by
  have addr : x.regs[5]+0xffffffffffffffc8#64 = 0x123ff08#64 := by rw [regs.bp]; decide
  have saved : memLoad x.ram 0x123ff08#64 64 = 0x123ff50#64 := info
  apply GuardCert.atPc pc
  journal_reg_step ip20195e with [ok]
  journal_reg_step ip201961 with [ok]
  journal_reg_step ip201968 with [ok]
  refine jump ip20196c 0x2017a7 (by decide +kernel) (by decide) rfl ?_
  journal_reg_step ip2017a7 with [addr,saved,ok]
  journal_read_step ip2017aa with [addr,saved,ok]
  · direct_guard [addr,saved,ok]
  journal_direct_jcc32 ip2017ae to 0x20186f else 0x2017b4
  apply GuardCert.done
  have eqZero (af : Bool) : condHolds 4#4 (testSpec af 0#64 0#64) = true := rfl
  have neZero (af : Bool) : condHolds 5#4 (testSpec af 0#64 0#64) = false := rfl
  refine ⟨?_,⟨by simpa using regs.sp,by simpa using regs.bp,by simpa using regs.bx⟩,
    by simp,rfl⟩
  simp [eqZero,neZero]

theorem tf_call (pc : x.pc = 0x2017b4) (regs : StackRegs i 0x123fef0 x)
    (info : x.regs[15] = 0x123ff50) : GuardCert 5 x (TfCall i x) := by
  have ptr : x.regs[15] = 0x123ff50#64 := info
  have push : x.regs[4]-8#64 = 0x123fef8#64 := regs.push
  apply GuardCert.atPc pc
  journal_read_step ip2017b4 with [ptr,push,regs.bx]
  · direct_guard [ptr,push,regs.bx]
  journal_reg_step ip2017b7 with [ptr,push,regs.bx]
  journal_direct_step ip2017be with [ptr,push,regs.bx]
  journal_direct_step ip2017c3 with [ptr,push,regs.bx]
  journal_direct_call ip2017c5 to 0x206ef0 return 0x2017ca with [regs.sp]
  · direct_guard [ptr,push,regs.bx]
  rw [push]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simpa using regs.bp,by simpa using regs.bx,?_,by simpa using info,
    ?_,by simp [Form.xor_self],?_,rfl⟩
  · simp
  · simp [tf]
  · simp; rfl

theorem clear_tf (pc : x.pc = 0x20195e) (ok : x.regs[0] = 0)
    (regs : StackRegs i 0x123fef0 x) (info : memLoad x.ram 0x123ff08 64 = 0x123ff50) :
    GuardCert clearTfCost x (TfCleared i x) := by
  unfold clearTfCost
  refine (tf_status pc ok regs info).bind ?_
  rintro y ⟨ip,live,arg,ram⟩
  refine (tf_call ip live arg).bind ?_
  intro t call
  have c : TfCall i x t := ⟨call.pc,call.sp,call.bp,call.bx,
    by rw [← ram]; exact call.entry,call.info,call.dst,call.byte,call.len,
    by rw [← ram]; exact call.mem⟩
  exact (ColdGuard.Fill.run c.caller ⟨by decide,by decide⟩
    (fun _ => (proc_off i).sub 512 176 (by decide) (by decide))).weaken fun _ out => c.cleared out

end Kernel.Proofs.Direct.RoleLoader.Journal
