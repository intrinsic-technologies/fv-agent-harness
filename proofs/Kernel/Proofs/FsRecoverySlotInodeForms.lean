import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.FsRecoveryInodeSites
import Kernel.Proofs.ProcessRunSlot

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

slot_rule PrepMap.test32_ok

namespace FsRecovery.Inode
def andMem64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x21 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) (.rmw 1) (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 8
  eval x q :=
    let k := 3+am.tail.length
    let a := x.ea am k
    let out := andSpec (oracleBit (oracleSkip q.oracle 464)) (memLoad x.ram a 64)
      (x.reg (Direct.Form.operandReg rex r))
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem andMem64_local (rex r am) : Local (andMem64 rex r am) := by
  apply Direct.Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (3+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64) (guard.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [andMem64]
  erw [rd]; rfl

def storeImm8 (am : AddrMode) (v : BitVec 8) : Form where
  bytes := 0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 v)
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 8)⟩

end FsRecovery.Inode

slot_rule FsRecovery.Inode.shr32_ok
slot_rule FsRecovery.Inode.rolCL_ok
slot_rule FsRecovery.Inode.andMem64_ok
slot_rule FsRecovery.Inode.storeImm8_ok
slot_rule FsRecovery.Inode.storeImm8_local
slot_rule FsRecovery.Inode.ip2032e0
slot_rule FsRecovery.Inode.ip2032e1
slot_rule FsRecovery.Inode.ip2032e4
slot_rule FsRecovery.Inode.ip2032e6
slot_rule FsRecovery.Inode.ip2032e8
slot_rule FsRecovery.Inode.ip2032ea
slot_rule FsRecovery.Inode.ip2032f1
slot_rule FsRecovery.Inode.ip2032f8
slot_rule FsRecovery.Inode.ip2032fc
slot_rule FsRecovery.Inode.ip2032fe
slot_rule FsRecovery.Inode.ip203305
slot_rule FsRecovery.Inode.ip203307
slot_rule FsRecovery.Inode.ip203308
slot_rule FsRecovery.Inode.ip203309
slot_rule FsRecovery.Inode.ip203310
slot_rule FsRecovery.Inode.ip203312
slot_rule FsRecovery.Inode.ip203314
slot_rule FsRecovery.Inode.ip203320
slot_rule FsRecovery.Inode.ip203323
slot_rule FsRecovery.Inode.ip20332a
slot_rule FsRecovery.Inode.ip20332c
slot_rule FsRecovery.Inode.ip203333
slot_rule FsRecovery.Inode.ip203335
slot_rule FsRecovery.Inode.ip203337
slot_rule FsRecovery.Inode.ip203339
slot_rule FsRecovery.Inode.ip203340
slot_rule FsRecovery.Inode.ip203343
slot_rule FsRecovery.Inode.ip203346
slot_rule FsRecovery.Inode.ip20334e
slot_rule FsRecovery.Inode.ip203359
slot_rule FsRecovery.Inode.ip20335b
slot_rule FsRecovery.Inode.ip203366
slot_rule FsRecovery.Inode.ip20336d
slot_rule FsRecovery.Inode.ip203377
slot_rule FsRecovery.Inode.ip20337e
slot_rule FsRecovery.Inode.ip20337f
end Kernel.Proofs.Direct.SlotModel
