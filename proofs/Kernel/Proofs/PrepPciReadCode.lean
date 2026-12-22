import Kernel.Proofs.PrepPciTopology
import Kernel.Proofs.IntegerRules
import Kernel.Proofs.StackRules

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def relCall (pc target : Addr) : BitVec 32 := (target - (pc + 5)).setWidth 32

def CallCode (pc target : Addr) : Prop :=
  Encoded pc (Form.call (relCall pc target)).bytes ∧
  pc + 5 + (relCall pc target).signExtend 64 = target ∧
  pc ≠ 0x208000 ∧ pc ≠ 0x2074a0 ∧ inText (pc + 5)

instance (pc target : Addr) : Decidable (CallCode pc target) := by
  unfold CallCode inText
  infer_instance

def Immediate (pc : Addr) (op : UInt8) (v : BitVec 32) : Prop :=
  Encoded pc (Form.imm32 op v).bytes ∧ pc ≠ 0x208000 ∧ pc ≠ 0x2074a0 ∧ inText (pc + 5)

instance (pc : Addr) (op : UInt8) (v : BitVec 32) : Decidable (Immediate pc op v) := by
  unfold Immediate inText
  infer_instance

def ReadCode (pc : Addr) (a : UInt32) : Prop :=
  Immediate pc 0xbf 0xcf8 ∧ Immediate (pc+5) 0xbe a.toBitVec ∧
  CallCode (pc+10) 0x2074d5 ∧ Immediate (pc+15) 0xbf 0xcfc ∧
  CallCode (pc+20) 0x2074e8 ∧ (query a).selected = true

instance (pc : Addr) (a : UInt32) : Decidable (ReadCode pc a) := by
  unfold ReadCode
  infer_instance

omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b10b : ReadCode 0x20b10b 0x80300000 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b131 : ReadCode 0x20b131 0x802e0800 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b155 : ReadCode 0x20b155 0x80c10000 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b179 : ReadCode 0x20b179 0x80300008 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b1a2 : ReadCode 0x20b1a2 0x8030000c := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b1c6 : ReadCode 0x20b1c6 0x80300004 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b1e8 : ReadCode 0x20b1e8 0x802e0808 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b211 : ReadCode 0x20b211 0x802e080c := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b23a : ReadCode 0x20b23a 0x802e0804 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b25d : ReadCode 0x20b25d 0x802e0818 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b286 : ReadCode 0x20b286 0x802e0820 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b2aa : ReadCode 0x20b2aa 0x802e0824 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b2ce : ReadCode 0x20b2ce 0x802e0828 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b2f2 : ReadCode 0x20b2f2 0x802e082c := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b316 : ReadCode 0x20b316 0x80c10008 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b33f : ReadCode 0x20b33f 0x80c1000c := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b363 : ReadCode 0x20b363 0x80c10004 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b384 : ReadCode 0x20b384 0x80c10010 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b3f4 : ReadCode 0x20b3f4 0x80300010 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b483 : ReadCode 0x20b483 0x80300010 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b518 : ReadCode 0x20b518 0x80300010 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b5bc : ReadCode 0x20b5bc 0x80300010 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem read_20b63b : ReadCode 0x20b63b 0x80300004 := by decide +kernel

end Kernel.Proofs.Direct.PrepPci
