import Kernel.Proofs.FsRunResolveScan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {s : Addr} {cur : BitVec 32} {k r j : Nat}

structure AtByte (x y : View) (s : Addr) (cur : BitVec 32) (r j : Nat) (z : View) : Prop
    extends Cursor x s cur r z where
  pc : z.pc = if r = j then 0x20421b else 0x203fe2
  index : z.regs[1] = bump r
  ram : z.ram = y.ram

theorem scan_end (c : Cursor x s cur k y) (h : Scanning y r 0x203fc8 z)
    (buf : Buffer x.regs[2]) (nul : Terminated y.ram x.regs[2] j) (le : r ≤ j) :
    Cert 5 z (AtByte x y s cur r j) := by
  have lim := nul.small
  have small : r < 256 := by omega
  have low := SlotInit.move_low (k := r) (by omega)
  have base := (h.rest 12 (by decide) (by decide)).trans c.buf
  apply Cert.atPc h.pc
  slot_step ip203fc8 with [Direct.PrepMap.cmpImm32,h.index]
  refine Cert.jcc32 ip203fce 0x20421b 0x203fd4 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,below_limit small,Bool.false_eq_true,ite_false]
  slot_step ip203fd4 with [Direct.PrepCert.Form.move32X,h.index,low]
  slot_step ip203fd7 with [Direct.Form.cmpMem8Imm8X,Direct.Form.memCmp,
    Direct.Form.memCmpByte,base,h.ram]
  · exact buf.input small
  refine Cert.jcc32 ip203fdc 0x20421b 0x203fe2 (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,rfl⟩
  · simpa using (h.rest 4 (by decide) (by decide)).trans c.sp
  · simpa using (h.rest 5 (by decide) (by decide)).trans c.bp
  · simpa using base
  · simpa using (h.rest 3 (by decide) (by decide)).trans c.name
  · simpa using (h.rest 8 (by decide) (by decide)).trans c.curReg
  · simp
  · simpa using (h.rest 14 (by decide) (by decide)).trans c.ino
  · simpa using (h.rest 15 (by decide) (by decide)).trans c.dir
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
    have eq : memLoad y.ram (x.regs[2]+bump r) 8 = 0#8 ↔ r = j := nul.test le
    simp [eq]
  · simpa using h.index

theorem separators (pc : y.pc = 0x203f99) (c : Cursor x s cur k y)
    (buf : Buffer x.regs[2]) (nul : Terminated y.ram x.regs[2] j)
    (run : Slashes y.ram x.regs[2] k r) (le : r ≤ j) :
    Cert (4 + ((5*(r-k)+2) + 5)) y (AtByte x y s cur r j) := by
  have lt := Nat.lt_of_le_of_lt run.le run.small
  refine (scan_enter pc c.pos lt).bind fun _ h => ?_
  exact (scan_loop h c.buf buf run).bind fun _ u => scan_end c u buf nul le

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
