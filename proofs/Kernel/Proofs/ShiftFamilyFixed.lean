import Kernel.Proofs.PrepPciLatch
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.RandomRunRotate
import Kernel.Proofs.UserMapRunRegs
import X86Proofs.Instructions.Ror.Generated.R.Step
import X86Proofs.Instructions.Shl.Generated.R8.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

irq_rule X86Proofs.shl_r32_imm8_rex_step
irq_rule X86Proofs.shr_r32_imm8_step
irq_rule X86Proofs.shr_r32_imm8_rex_step
irq_rule X86Proofs.rol_r64_imm8_step
irq_rule X86Proofs.sar_r32_imm8_step
irq_rule X86Proofs.sar_r32_imm8_rex_step
irq_rule X86Proofs.ror_r32_imm8_step
irq_rule X86Proofs.ror_r32_imm8_rex_step
irq_rule X86Proofs.ror_r64_imm8_step
irq_rule X86Proofs.shl_r8_imm8_step

inductive ShiftKind where
  | shl | shr | rol | sar | ror
  deriving DecidableEq

def ShiftKind.selector : ShiftKind → BitVec 3
  | .shl => 4
  | .shr => 5
  | .rol => 0
  | .sar => 7
  | .ror => 1

def ShiftKind.bits : ShiftKind → Nat → Nat
  | .shl => shlOracleBits
  | .shr => shrOracleBits
  | .rol => rolOracleBits
  | .sar => sarOracleBits
  | .ror => rorOracleBits

def ShiftKind.result {n : Nat} (op : ShiftKind) (old : StatusFlags)
    (q : Runtime.Oracle) (c : Nat) (v : BitVec n) : BitVec n × StatusFlags :=
  match op with
  | .shl => shlSpec old (oracleBit q) (shlOracleAF q c) c v
  | .shr => shrSpec old (oracleBit q) (shrOracleAF q c) c v
  | .rol => rolSpec old (oracleBit q) c v
  | .sar => sarSpec old (oracleBit q) (sarOracleAF q c) c v
  | .ror => rorSpec old (oracleBit q) c v

theorem ShiftKind.zero {n : Nat} (op : ShiftKind) (old : StatusFlags)
    (q : Runtime.Oracle) (v : BitVec n) :
    op.bits 0 = 0 ∧ (op.result old q 0 v).2 = old := by
  cases op <;> exact ⟨rfl,rfl⟩

def ShiftKind.fixed (op : ShiftKind) (n : Nat) (bs : List UInt8) (r : BitVec 5)
    (c : Nat) : Form :=
  alu bs r (op.bits c) fun x q =>
    op.result (StatusFlags.ofRFLAGS x.flags) q c ((x.reg r).setWidth n)

abbrev shl32 := PrepPci.shl32

theorem shl32_ok (m v : UInt8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (shl32 m v) :=
  PrepPci.shl32_ok m v hm hu

theorem shl32_local (m v) : Local (shl32 m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def shl32X (rex m v : UInt8) : Form :=
  ShiftKind.fixed .shl 32 [rex,0xc1,m,v] (rmReg rex m) (shiftCount 32 v.toBitVec)

theorem shl32X_ok (rex m v : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (shl32X rex m v) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.shl_r32_imm8_rex_step s h rex m v hr hm hu hc lo

theorem shl32X_local (rex m v) : Local (shl32X rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def shr32 (m v : UInt8) : Form :=
  ShiftKind.fixed .shr 32 [0xc1,m,v] (gprNumber 0 0 (modrmRm m)) (shiftCount 32 v.toBitVec)

theorem shr32_ok (m v : UInt8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 5) : Verified (shr32 m v) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.shr_r32_imm8_step s h m v hm hu hc lo

theorem shr32_local (m v) : Local (shr32 m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def shr32X (rex m v : UInt8) : Form :=
  ShiftKind.fixed .shr 32 [rex,0xc1,m,v] (rmReg rex m) (shiftCount 32 v.toBitVec)

theorem shr32X_ok (rex m v : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 5) : Verified (shr32X rex m v) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.shr_r32_imm8_rex_step s h rex m v hr hm hu hc lo

theorem shr32X_local (rex m v) : Local (shr32X rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

abbrev rol32 := RandomRun.rol32

abbrev rol32X := RandomRun.rol32X

def rol64 (rex m v : UInt8) : Form :=
  ShiftKind.fixed .rol 64 [rex,0xc1,m,v] (rmReg rex m) (shiftCount 64 v.toBitVec)

def sar32 (m v : UInt8) : Form :=
  ShiftKind.fixed .sar 32 [0xc1,m,v] (gprNumber 0 0 (modrmRm m)) (shiftCount 32 v.toBitVec)

def sar32X (rex m v : UInt8) : Form :=
  ShiftKind.fixed .sar 32 [rex,0xc1,m,v] (rmReg rex m) (shiftCount 32 v.toBitVec)

abbrev sar64 := UserMap.sar64

theorem sar64_ok (rex m v : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (sar64 rex m v) :=
  UserMap.sar64_ok rex m v hr hm hu

theorem sar64_local (rex m v) : Local (sar64 rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def ror32 (m v : UInt8) : Form :=
  ShiftKind.fixed .ror 32 [0xc1,m,v] (gprNumber 0 0 (modrmRm m)) (shiftCount 32 v.toBitVec)

def ror32X (rex m v : UInt8) : Form :=
  ShiftKind.fixed .ror 32 [rex,0xc1,m,v] (rmReg rex m) (shiftCount 32 v.toBitVec)

def ror64 (rex m v : UInt8) : Form :=
  ShiftKind.fixed .ror 64 [rex,0xc1,m,v] (rmReg rex m) (shiftCount 64 v.toBitVec)

def shl8 (m v : UInt8) : Form :=
  let c := shiftCount 8 v.toBitVec
  let r := gprNumber 0 0 (modrmRm m)
  PrepParams.byteAlu [0xc0,m,v] r (shlOracleBits c) fun x q =>
    shlSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) (shlOracleAF q c) c
      ((x.reg r).setWidth 8)

theorem shl8_local (m v) : Local (shl8 m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Kernel.Proofs.Direct.Form
