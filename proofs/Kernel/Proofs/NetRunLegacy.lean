import Kernel.Proofs.LoaderBoundarySlot

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Form
export Kernel.Proofs.Direct.Form (subImm32)

def legacyStoreImm8 (am : AddrMode) (v : BitVec 8) : Form where
  bytes := 0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 v)
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 8)⟩

def legacyStoreImm16 (am : AddrMode) (v : BitVec 16) : Form where
  bytes := 0x66 :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 16 v)
  book := record (5+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (5+am.tail.length)) 2
  eval x _ :=
    let k := 5+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 16)⟩

end Form

slot_rule Form.subImm32_ok
slot_rule Form.subImm32_local
slot_rule Form.legacyStoreImm8_ok
slot_rule Form.legacyStoreImm8_local
slot_rule Form.legacyStoreImm16_ok
slot_rule Form.legacyStoreImm16_local

end Kernel.Proofs.Direct.SlotModel
