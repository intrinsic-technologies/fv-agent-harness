import Kernel.Proofs.ConsoleRunMacRead

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {i : Nat} {up : Bool} {mac : MacAddr} {count : Nat}

def deviceByte (mac : MacAddr) (up : Bool) (i : Nat) : UInt8 :=
  if up then baByte mac.toBytes i else 0

structure MacEntry (x : View) (up : Bool) (y : View) : Prop extends Borrow.RegPost x 0x208c11 [0,1,6] y where
  si : y.regs[6] = 0x62a9c6
  cx : y.regs[1] = 0
  mask : y.regs[0].setWidth 8 = if up then 0xff else 0

theorem macEntry (pc : x.pc = 0x208bfe) (fields : Report.Fields mac up count x.ram) :
    GuardCert 5 x (MacEntry x up) := by
  apply (flag pc fields).bind (m := 4)
  intro a h
  apply (Masked.online h.pc).bind (m := 2)
  rintro b ⟨result,control⟩
  apply (Borrow.mac_start result.pc).weaken
  intro y init
  refine ⟨⟨init.pc,init.ram.trans (result.ram.trans h.ram),
    init.control.trans (control.trans h.control),?_⟩,init.si,init.cx,?_⟩
  · exact ((h.keep.trans result.keep).mono (by simp)).trans (init.keep.mono (by simp))
  · rw [init.keep 0 (by decide) (by decide),result.ax,h.ax]
    cases up <;> decide

structure MacSelected (x : View) (mac : MacAddr) (up : Bool) (i : Nat) (y : View) : Prop
    extends Borrow.RegPost x 0x208c16 [2] y where
  dl : y.regs[2].setWidth 8 = (deviceByte mac up i).toBitVec

theorem selectMac (pc : x.pc = 0x208c11) (si : x.regs[6] = 0x62a9c6)
    (cx : x.regs[1] = bump i) (hi : i < 6)
    (mask : x.regs[0].setWidth 8 = if up then 0xff else 0)
    (fields : Report.Fields mac up count x.ram) :
    GuardCert 2 x (MacSelected x mac up i) := by
  apply (load pc si cx hi).bind (m := 1)
  intro a h
  apply (Borrow.mac_byte h.pc).weaken
  intro y out
  refine ⟨⟨out.pc,out.ram.trans h.ram,out.control.trans h.control,h.keep.trans out.keep⟩,?_⟩
  rw [out.dl,h.dl,h.keep 0 (by decide) (by decide),mask,deviceByte]
  cases up with
  | false => exact BitVec.and_zero
  | true =>
    have byte : memLoad x.ram (0x62a9c6+bump i) 8 = (baByte mac.toBytes i).toBitVec := by
      rw [memLoad_8]
      change ((peek x.ram (0x62a9c6+bump i)).getD 0).toBitVec = _
      rw [fields.source rfl i hi]
      rfl
    rw [byte]
    exact BitVec.and_allOnes

end Kernel.Proofs.Direct.Console.Payload

namespace Kernel.Proofs.Registry.PC
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_mixed Console.Payload.macEntry
registry_mixed Console.Payload.selectMac

end Kernel.Proofs.Registry.PC
