import Kernel.Proofs.PortCodecHexBuffer
import Kernel.Proofs.PortCodecHexChoose

namespace Kernel.Proofs.Direct.Console.Hex
open X86.Machine X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Written (next : Addr) (scratch : List Nat) (i : Nat) (ch : UInt8)
    (x y : View) : Prop where
  pc : y.pc = next
  keep : KeepsRegs scratch x.regs y.regs
  output : Output i [ch] x.ram y.ram

variable {pc : Addr} {disp : BitVec 8} {x y : View} {v k i : Nat}

private theorem storeCharacter {rex : UInt8} {r : BitVec 3} {am : AddrMode} {next : Addr}
    {ch : UInt8} {scratch : List Nat}
    (site : Site pc (Form.store8X rex r am)) (ip : y.pc = pc)
    (endpc : pc + BitVec.ofNat 64 (3+am.tail.length) = next)
    (ea : y.ea am (3+am.tail.length) = Tx.atByte i)
    (byte : (y.reg (Form.operandReg rex r)).setWidth 8 = ch.toBitVec) (hi : i < 280)
    (keep : KeepsRegs scratch x.regs y.regs) (ram : y.ram = x.ram) :
    GuardCert 1 y (Written next scratch i ch x) := by
  refine .issue site ip ?_ (fun _ => ?_) (fun _ => ?_)
  · change Inside Workspace (y.ea am (3+am.tail.length)) 1
    rw [ea]
    exact writable hi
  · change SafeJournal (Write.store (y.ea am (3+am.tail.length))
      ((y.reg (Form.operandReg rex r)).setWidth 8)).journal
    rw [ea]
    exact journal hi _
  · refine .done ⟨?_,keep,?_⟩
    · change y.pc + BitVec.ofNat 64 (3+am.tail.length) = next
      rw [ip,endpc]
    · change Output i [ch] x.ram (memStore y.ram (y.ea am (3+am.tail.length))
        ((y.reg (Form.operandReg rex r)).setWidth 8))
      rw [ea,byte,ram]
      exact Output.single hi ch x.ram

theorem MacSites.write (code : MacSites pc) (ip : x.pc = pc) (hk : k < 8)
    (val : (x.regs[6].setWidth 32).toNat = v) (cx : x.regs[1] = bump (4*k))
    (ptr : x.regs[14] = Tx.atByte i) (hi : i < 280) :
    GuardCert 10 x (Written (pc+33) [7,8,9] i (ascii (nibble v k)) x) := by
  refine (code.extract ip hk val cx).bind (m := 7) fun _ h =>
    (code.chooseByte h (nibble_lt v k)).bind (m := 1) fun z hz => ?_
  refine storeCharacter code.store hz.ip ?_ ?_ hz.byte hi hz.keep hz.ram
  · rw [BitVec.add_assoc]; rfl
  · change z.regs[14]+0#64 = _
    rw [BitVec.add_zero,hz.keep 14 (by decide) (by decide),ptr]

theorem WordSites.write (code : WordSites pc disp) (ip : x.pc = pc) (hk : k < 8)
    (val : (x.regs[0].setWidth 32).toNat = v) (cx : x.regs[1] = bump (4*k))
    (ptr : x.regs[14]+disp.signExtend 64 = Tx.atByte i) (hi : i < 280) :
    GuardCert 10 x (Written (pc+31) [2,6,7] i (ascii (nibble v k)) x) := by
  refine (code.extract ip hk val cx).bind (m := 7) fun _ h =>
    (code.chooseByte h (nibble_lt v k)).bind (m := 1) fun z hz => ?_
  refine storeCharacter code.store hz.ip ?_ ?_ hz.byte hi hz.keep hz.ram
  · rw [BitVec.add_assoc]; rfl
  · change z.regs[14]+disp.signExtend 64 = _
    rw [hz.keep 14 (by decide) (by decide),ptr]

end Kernel.Proofs.Direct.Console.Hex
