import Kernel.Proofs.FamilyExecPreArgvStrRet
import Kernel.Proofs.FsRecoverySlotForms
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.FamilyExecPreArgvStr

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip201a72
slot_rule ProcessRun.ExecPre.ip201a79
slot_rule ProcessRun.ExecPre.ip201a7c
slot_rule ProcessRun.ExecPre.ip201a84
slot_rule ProcessRun.ExecPre.ip201a87
slot_rule ProcessRun.ExecPre.ip201a8a
slot_rule ProcessRun.ExecPre.ip201a91
slot_rule ProcessRun.ExecPre.ip201a97
slot_rule ProcessRun.ExecPre.ip201a99
slot_rule ProcessRun.ExecPre.ip201aa8
slot_rule ProcessRun.ExecPre.ip201aac
slot_rule ProcessRun.ExecPre.ip201ab3

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

structure StrCounted (rs : Direct.ProcessRun.Regs) (k : Nat) (z : View) : Prop
    extends StrReturned rs k z where
  count : z.regs[13] = (vecCount z.ram).setWidth 64

theorem idx_succ (k : Nat) : BitVec.ofNat 64 (8*k) + 8#64 = BitVec.ofNat 64 (8*(k+1)) := by
  rw [Nat.mul_succ,BitVec.ofNat_add]

theorem cmpBranchNotEqual {w : Nat} (x y : BitVec w) : condHolds 5#4 (cmpSpec x y) = !(x == y) :=
  Direct.neq_branch x y

theorem stroff_val (c : BitVec 32) (h : c.toNat ≤ 31) :
    (c.setWidth 64 <<< 3 + 0x211b20#64).toNat = c.toNat * 8 + 0x211b20 := by
  rw [BitVec.add_comm]
  have lt := c.isLt
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] <;> omega

theorem stroff_addr (c : BitVec 32) (h : c.toNat ≤ 31) :
    0x210b10 ≤ (c.setWidth 64 <<< 3 + 0x211b20#64).toNat ∧
      (c.setWidth 64 <<< 3 + 0x211b20#64).toNat + 64/8 ≤ 0x211d60 := by
  rw [stroff_val c h]
  omega

theorem stroff_guard {a : Addr} (h : 0x210b10 ≤ a.toNat ∧ a.toNat + 64/8 ≤ 0x211d60) :
    Inside Workspace a 8 :=
  ⟨by omega, by omega, fun _ lo hi => .inl ⟨by omega, by omega⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
