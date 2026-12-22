import Kernel.Proofs.NanoTimeSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def boot (m : Ram) := memLoad m 0x629968 64
def mhz (m : Ram) := memLoad m 0x20d200 64
def whole (t d : Addr) := (t / d) * 1000
def scaledRem (t d : Addr) := (t % d) * 1000
def fraction (t d : Addr) := scaledRem t d / d
def nanos (t d : Addr) := fraction t d + whole t d

structure Conversion (p : Addr) (subDisp loadDisp : BitVec 32) : Prop where
  sub : Site p (Form.subLoad64 0x48 0 (.rip subDisp))
  subTarget : p+7+subDisp.signExtend 64 = 0x629968
  load : Site (p+7) (Form.load64 0x48 1 (.rip loadDisp))
  loadTarget : p+7+7+loadDisp.signExtend 64 = 0x20d200
  clear₁ : Site (p+14) (Form.xor32 0xd2)
  div₁ : Site (p+16) (Form.div64 0x48 0xf1)
  mul₁ : Site (p+19) (Form.imul64Imm32 0x48 0xf0 1000)
  mul₂ : Site (p+26) (Form.imul64Imm32 0x48 0xc2 1000)
  clear₂ : Site (p+33) (Form.xor32 0xd2)
  div₂ : Site (p+35) (Form.div64 0x48 0xf1)

theorem standalone : Conversion 0x206d69 0x422bf8 0x6489 :=
  ⟨ip206d69,by decide +kernel,ip206d70,by decide +kernel,ip206d77,ip206d79,
    ip206d7c,ip206d83,ip206d8a,ip206d8c⟩

theorem inlined : Conversion 0x206dcc 0x422b95 0x6426 :=
  ⟨ip206dcc,by decide +kernel,ip206dd3,by decide +kernel,ip206dda,ip206ddc,
    ip206ddf,ip206de6,ip206ded,ip206def⟩

structure Converted (p : Addr) (x : View) (t d : Addr) (y : View) : Prop where
  pc : y.pc = p+38
  ax : y.regs[0] = fraction t d
  cx : y.regs[1] = d
  dx : y.regs[2] = scaledRem t d % d
  si : y.regs[6] = whole t d
  regs : KeepsRegs [0,1,2,6] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  ram : y.ram = x.ram

theorem boot_input : Inside Inputs 0x629968 8 := by direct_bounds
theorem mhz_input : Inside Inputs 0x20d200 8 := by direct_bounds

theorem convert {p : Addr} {a b : BitVec 32} (sites : Conversion p a b)
    {x : View} (ip : x.pc = p) {tick start d : Addr}
    (ax : x.regs[0] = tick) (first : boot x.ram = start) (freq : mhz x.ram = d)
    (nz : d ≠ 0) : Cert 8 x (Converted p x (tick-start) d) := by
  unfold boot at first
  unfold mhz at freq
  apply Cert.atPc ip
  refine Cert.issue sites.sub rfl ?_ (fun _ => ?_)
  · change Inside Inputs (p+7+a.signExtend 64) 8
    rw [sites.subTarget]
    exact boot_input
  change Cert 7 ⟨p+7,Vector.set x.regs (gprIndex 0)
      (x.regs[0] - memLoad x.ram (p+7+a.signExtend 64) 64),
    (subSpec x.regs[0] (memLoad x.ram (p+7+a.signExtend 64) 64)).2.store x.flags,x.ram⟩ _
  rw [sites.subTarget,first,ax]
  refine Cert.load64Rip sites.load 0x20d200 (p+14) sites.loadTarget
    (BitVec.add_assoc p 7 7) rfl mhz_input ?_
  rw [freq]
  reg_step sites.clear₁ with [Form.xor32,BitVec.add_assoc]
  reg_step sites.div₁ with [Form.div64,Form.div64_quot,Form.div64_rem,BitVec.add_assoc]
  · exact Form.div64_zero_high _ _ nz
  reg_step sites.mul₁ with [Form.imul64Imm32,Form.mulImm32,Form.imul64_value,BitVec.add_assoc]
  reg_step sites.mul₂ with [Form.imul64Imm32,Form.mulImm32,Form.imul64_value,BitVec.add_assoc]
  reg_step sites.clear₂ with [Form.xor32,BitVec.add_assoc]
  reg_step sites.div₂ with [Form.div64,Form.div64_quot,Form.div64_rem,BitVec.add_assoc]
  · exact Form.div64_zero_high _ _ nz
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,⟨_,rfl⟩,rfl⟩
  · simp [fraction,scaledRem]
  · simp
  · simp [scaledRem]
  · simp [whole]
  · intro j hj free
    simp at free
    obtain ⟨a0,a1,a2,a6⟩ := free
    simp [Ne.symm a0,Ne.symm a1,Ne.symm a2,Ne.symm a6]

end Kernel.Proofs.Direct.NanoTime
