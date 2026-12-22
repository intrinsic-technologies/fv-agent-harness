import Kernel.Proofs.ShiftFamilyFixed
import Kernel.Proofs.RegisterExtra
import X86Proofs.Instructions.Rol.Generated.Cl.Step
import X86Proofs.Instructions.Ror.Generated.Cl.Step
import X86Proofs.Instructions.Sar.Generated.Cl.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

irq_rule X86Proofs.shl_r32_one_step
irq_rule X86Proofs.shr_r32_one_step
irq_rule X86Proofs.rol_r32_one_step
irq_rule X86Proofs.sar_r32_one_step
irq_rule X86Proofs.ror_r32_one_step
irq_rule X86Proofs.shl_r32_one_rex_step
irq_rule X86Proofs.shr_r32_one_rex_step
irq_rule X86Proofs.rol_r32_one_rex_step
irq_rule X86Proofs.sar_r32_one_rex_step
irq_rule X86Proofs.ror_r32_one_rex_step
irq_rule X86Proofs.shl_r64_one_step
irq_rule X86Proofs.shr_r64_one_step
irq_rule X86Proofs.rol_r64_one_step
irq_rule X86Proofs.sar_r64_one_step
irq_rule X86Proofs.ror_r64_one_step
irq_rule X86Proofs.shl_r32_cl_step
irq_rule X86Proofs.rol_r32_cl_step
irq_rule X86Proofs.sar_r32_cl_step
irq_rule X86Proofs.ror_r32_cl_step
irq_rule X86Proofs.shl_r32_cl_rex_step
irq_rule X86Proofs.shr_r32_cl_rex_step
irq_rule X86Proofs.rol_r32_cl_rex_step
irq_rule X86Proofs.sar_r32_cl_rex_step
irq_rule X86Proofs.ror_r32_cl_rex_step
irq_rule X86Proofs.shr_r64_cl_step
irq_rule X86Proofs.rol_r64_cl_step
irq_rule X86Proofs.sar_r64_cl_step
irq_rule X86Proofs.ror_r64_cl_step

def ShiftKind.byCL (op : ShiftKind) (n : Nat) (bs : List UInt8) (r : BitVec 5) : Form where
  bytes := bs
  book := record bs.length (.variableBits fun regs =>
    op.bits (shiftCount n (regs[1].setWidth 8))) (fun _ => false)
  guard := noGuard
  eval x q :=
    let c := shiftCount n (x.regs[1].setWidth 8)
    let out := op.result (StatusFlags.ofRFLAGS x.flags) q.oracle c ((x.reg r).setWidth n)
    ⟨x.pc + BitVec.ofNat 64 bs.length,x.put r (out.1.setWidth 64),out.2.store x.flags,.none⟩

def shiftOne32 (op : ShiftKind) (m : UInt8) : Form :=
  op.fixed 32 [0xd1,m] (gprNumber 0 0 (modrmRm m)) 1

def shiftOne32X (op : ShiftKind) (rex m : UInt8) : Form :=
  op.fixed 32 [rex,0xd1,m] (rmReg rex m) 1

def shiftOne64 (op : ShiftKind) (rex m : UInt8) : Form :=
  op.fixed 64 [rex,0xd1,m] (rmReg rex m) 1

def shiftByCL32 (op : ShiftKind) (m : UInt8) : Form :=
  op.byCL 32 [0xd3,m] (gprNumber 0 0 (modrmRm m))

def shiftByCL32X (op : ShiftKind) (rex m : UInt8) : Form :=
  op.byCL 32 [rex,0xd3,m] (rmReg rex m)

def shiftByCL64 (op : ShiftKind) (rex m : UInt8) : Form :=
  op.byCL 64 [rex,0xd3,m] (rmReg rex m)

abbrev shrCL32 := RandomRun.shrCL32

abbrev rolCL64 := shiftByCL64 .rol

end Kernel.Proofs.Direct.Form
