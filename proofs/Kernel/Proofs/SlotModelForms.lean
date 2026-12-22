import Kernel.Proofs.SlotModelCertificate
import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Form
export Kernel.Proofs.Direct.Form
  (operandReg extendedReg local_of_mem cmpMem8 cmpMem8_local
   imm32X subImm8 mulImm32 shiftCL jcc32 jcc32_local
   jump jmp8 jmp32 jmp8_local jmp32_local
   pop ret move imm32 xor32 add8 compare8
   load32 jcc nop load64 or64 shl64 assign
   alu flagOp move32 imm64 signed32 lea cmov64
   add64 addImm32 cmpImm32 cmp32 inc64 inc32 test64
   shr64 orImm8 orImm32 popX nop1 cmp64 nop2
   read8 rom8 move_local imm32_local xor32_local add8_local compare8_local
   nop_local jcc_local pop_local load32_local ret_local load64_local or64_local
   shl64_local popX_local read8_local)

def push (op : UInt8) : Form where
  bytes := [op]
  book := record 1 .push (fun _ => false)
  guard x := Inside Workspace (x.sp - 8) 8
  eval x _ := ⟨x.pc+1,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.reg (shortReg op))⟩

def pushX (rex op : UInt8) : Form where
  bytes := [rex,op]
  book := record 2 .push (fun _ => false)
  guard x := Inside Workspace (x.sp - 8) 8
  eval x _ := ⟨x.pc+2,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.reg (extendedReg rex op))⟩

def call (disp : BitVec 32) : Form where
  bytes := 0xe8 :: immBytes 32 disp
  book := record 5 .push (fun _ => true)
  guard x := Inside Workspace (x.sp - 8) 8 ∧ (x.pc+5+disp.signExtend 64).toNat < 2^30
  eval x _ := ⟨x.pc+5+disp.signExtend 64,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.pc+5)⟩

def storeImm (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form where
  bytes := rex :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (7+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (7+am.tail.length)) 8
  eval x _ :=
    let k := 7+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 64)⟩

def store32 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x89 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (x.ea am k) ((x.reg (gprNumber 0 0 r)).setWidth 32)⟩

def store64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x89 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a (x.reg (operandReg rex r))⟩

def store8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x88 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a ((x.reg (operandReg rex r)).setWidth 8)⟩

def store8 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x88 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (2+am.tail.length)) 1
  eval x _ :=
    let k := 2+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (x.ea am k) ((x.reg (gprNumber 0 0 r)).setWidth 8)⟩

def storeImm8 (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Form where
  bytes := rex :: 0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 v)
  book := record (4+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (4+am.tail.length)) 1
  eval x _ :=
    let k := 4+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 8)⟩

def storeImm32 (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form where
  bytes := rex :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (7+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (7+am.tail.length)) 4
  eval x _ :=
    let k := 7+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 32)⟩

def orMem64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x09 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) (.rmw 1) (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 8
  eval x q :=
    let k := 3+am.tail.length
    let a := x.ea am k
    let out := orSpec (oracleBit (oracleSkip q.oracle 464)) (memLoad x.ram a 64)
      (x.reg (operandReg rex r))
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

def store32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x89 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 4
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a ((x.reg (operandReg rex r)).setWidth 32)⟩

end Form

slot_rule Form.push_ok
slot_rule Form.call_ok
slot_rule Form.pop_ok
slot_rule Form.ret_ok
slot_rule Form.move_ok
slot_rule Form.imm32_ok
slot_rule Form.xor32_ok
slot_rule Form.add8_ok
slot_rule Form.compare8_ok
slot_rule Form.load32_ok
slot_rule Form.store32_ok
slot_rule Form.storeImm_ok
slot_rule Form.jcc_ok
slot_rule Form.nop_ok
slot_rule Form.load64_ok
slot_rule Form.store64_ok
slot_rule Form.or64_ok
slot_rule Form.shl64_ok
slot_rule Form.assign_ok
slot_rule Form.alu_ok
slot_rule Form.flagOp_ok
slot_rule Form.move32_ok
slot_rule Form.imm64_ok
slot_rule Form.signed32_ok
slot_rule Form.lea_ok
slot_rule Form.cmov64_ok
slot_rule Form.add64_ok
slot_rule Form.addImm32_ok
slot_rule Form.cmpImm32_ok
slot_rule Form.cmp32_ok
slot_rule Form.inc64_ok
slot_rule Form.inc32_ok
slot_rule Form.test64_ok
slot_rule Form.shr64_ok
slot_rule Form.orImm8_ok
slot_rule Form.orImm32_ok
slot_rule Form.pushX_ok
slot_rule Form.popX_ok
slot_rule Form.nop1_ok
slot_rule Form.cmp64_ok
slot_rule Form.nop2_ok
slot_rule Form.store8X_ok
slot_rule Form.store8_ok
slot_rule Form.read8_ok
slot_rule Form.push_local
slot_rule Form.call_local
slot_rule Form.storeImm_local
slot_rule Form.store32_local
slot_rule Form.store64_local
slot_rule Form.store8X_local
slot_rule Form.store8_local
theorem Form.pushX_local (rex op) : Local (Form.pushX rex op) :=
  Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)
slot_rule Form.aluInput_ok
slot_rule Form.imm32X_ok
slot_rule Form.subImm8_ok
slot_rule Form.mulImm32_ok
slot_rule Form.shiftCL_ok
slot_rule Form.jmp8_ok
slot_rule Form.jmp32_ok
slot_rule Form.jcc32_ok
slot_rule Form.storeImm8_ok
slot_rule Form.storeImm32_ok
slot_rule Form.storeImm8_local
slot_rule Form.storeImm32_local

slot_rule Form.cmpMem8_ok
slot_rule Form.store32X_ok
slot_rule Form.store32X_local

namespace ClockRead
export Kernel.Proofs.Direct.ClockRead (form stamp stable)
end ClockRead
slot_rule ClockRead.checked
end Kernel.Proofs.Direct.SlotModel
