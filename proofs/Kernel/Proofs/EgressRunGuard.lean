import Kernel.Proofs.EgressRunCall
import Kernel.Proofs.IngressRunSlot

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip206520 : Site 0x206520 (Form.lea 0x48 0 (.base 2 (.d32 0xfffffa15))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206527 : Site 0x206527 (Direct.IngressFilter.cmpRax 0x48 0xfffffa4b) :=
  ⟨IngressFilter.cmpRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20652d : Site 0x20652d (Form.jcc32 2 0x1b5) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2066e8 : Site 0x2066e8 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2066ea : Site 0x2066ea Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

def next (n : Nat) : Addr := if 54 ≤ n ∧ n ≤ 1514 then 0x206533 else 0x2066e8

theorem guard_pc (len : Addr) :
    (if condHolds 2 (cmpSpec (len - 1515) 0xfffffffffffffa4b) then
      (0x2066e8 : Addr) else 0x206533) = next len.toNat := by
  simp only [Direct.PrepParams.cmp_jb,decide_eq_true_eq,BitVec.toNat_sub]
  change (if (2^64 - 1515 + len.toNat) % 2^64 < 18446744073709550155 then
    (0x2066e8 : Addr) else 0x206533) = _
  unfold next
  split <;> split <;> first | rfl | omega

variable {x y : View}

def entry (x : View) : View :=
  ⟨0x206520,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) (0x209523 : Addr)⟩

structure Guarded (x y : View) : Prop where
  pc : y.pc = next x.regs[2].toNat
  regs : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

private theorem cmp_effect (x : View) (q : Sample) :
    ((Direct.IngressFilter.cmpRax 0x48 0xfffffa4b).eval x q).apply x =
      ⟨x.pc+6,x.regs,(cmpSpec x.regs[0] 0xfffffffffffffa4b).store x.flags,x.ram⟩ := by
  simp only [Direct.IngressFilter.cmpRax,Form.flagOp,Effect.apply,Write.ram]
  rw [show (0xfffffa4b : BitVec 32).signExtend 64 = (0xfffffffffffffa4b : Addr) by decide +kernel]
  rfl

structure Rejected (x y : View) : Prop where
  pc : y.pc = 0x209523
  result : y.regs[0] = 0
  sp : y.sp = x.sp + 8
  regs : KeepsRegs [0,4] x.regs y.regs
  ram : y.ram = x.ram

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
