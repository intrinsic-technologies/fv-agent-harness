import Kernel.Proofs.UserCopyRunStrControl
import Kernel.Proofs.PrepParamsByteRegs

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem ip205e28 : Site 0x205e28 (PrepCert.Form.testBytes 0xc9) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytes_raw 0xc9 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip205e2a : Site 0x205e2a (PrepCert.Form.setByte 4 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 4 0xc0 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip205e31 : Site 0x205e31 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

variable {i : Fin 16} {s k : Addr} {x y z : View} {v : BitVec 8}

structure Stored (i : Fin 16) (s k : Addr) (v : BitVec 8) (x y z : View) : Prop extends
    Live i s k x z where
  pc : z.pc = if v = 0 then 0x205e35 else 0x205e50
  answer : v = 0 → z.regs[12] = k
  mem : z.ram = memStore y.ram (x.regs[6]+k) v

theorem test_byte (af : Bool) (v : BitVec 8) :
    condHolds 4#4 (testSpec af v v) = (v == 0) := by
  change (v &&& v == 0) = _
  rw [BitVec.and_self]

theorem test_result (af : Bool) (z : Bool) :
    let a := (mergeGPR 8 (setccSpec z) 0#64).setWidth 32
    condHolds 4#4 (testSpec af a a) = !z := by cases z <;> rfl

theorem store (pc : y.pc = 0x205e1f) (a : Live i s k x y)
    (byte : y.regs[1].setWidth 8 = v)
    (stack : Inside Workspace s 64) (ptr : memLoad y.ram s 64 = x.regs[6])
    (out : Inside Workspace (x.regs[6]+k) 1) : Cert 8 y (Stored i s k v x y) := by
  have inp : Inside Inputs s 8 := by
    simpa using (stack.sub 0 8 (by decide)).mono (Q := Inputs) (fun _ => .inl)
  have off : y.regs[5]+0xffffffffffffffd0#64 = s := by rw [a.bp]; simp [BitVec.add_assoc]
  apply Cert.atPc pc
  str_dest [off,ptr,a.pos,byte]
  reg_step ip205e28 with [PrepCert.Form.testBytes,byte]
  reg_step ip205e2a with [PrepCert.Form.setByte,PrepParams.byteWrite,test_byte]
  str_set_result [test_byte,a.pos]
  reg_step ip205e31 with [PrepMap.test32]
  direct_jcc ip205e33 to 0x205e50 else 0x205e35
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [a.sp,a.bp,a.slot,a.va,a.len,a.pos,test_result]
  all_goals intro eq; simp [eq]

theorem nul (a : Stored i s k 0 x y z) : Cert 2 z (Leave s k z) := by
  have pc := a.pc.trans (ite_eq_left rfl)
  apply Cert.atPc pc
  direct_jump ip205e35 to 0x205e61
  str_answer []
  apply Cert.done
  exact ⟨rfl,by simp [a.sp],by simp [a.answer rfl],rfl⟩

end Kernel.Proofs.Direct.UserCopy.Str
