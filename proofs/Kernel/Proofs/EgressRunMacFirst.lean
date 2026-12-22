import Kernel.Proofs.IngressRunSource

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.IngressFilter (cfgPtr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def octet (f : ByteArray) (i : Nat) := (PacketFilter.byteAt f i).toBitVec
def configured (m : Ram) (i : Nat) := memLoad m (cfgPtr + bump i) 8
def same (m : Ram) (f : ByteArray) (i : Nat) := octet f i == configured m i

def tested (f : ByteArray) (i : Nat) (x : View) :=
  (cmpSpec (octet f i) (configured x.ram i)).store x.flags

theorem config_safe (i : Nat) (hi : i < 22) : Inside Inputs (cfgPtr + bump i) 1 := by
  have area : Inside Inputs cfgPtr 22 := by unfold cfgPtr; direct_bounds
  exact area.sub i 1 hi

variable {x y : View} {f : ByteArray} {i n : Nat} {pc pc' pass : Addr}
  {r : BitVec 5} {am : AddrMode} {pre : List UInt8} {Q : View → Prop}

structure Probe (f : ByteArray) (i : Nat) (pass : Addr) (x y : View) : Prop where
  pc : y.pc = if same x.ram f i then pass else 0x2066e8
  keep : KeepsRegs [0,1,8] x.regs y.regs
  ram : y.ram = x.ram

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
