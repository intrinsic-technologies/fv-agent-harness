import Kernel.Proofs.PrepCopyExtra
import Kernel.Proofs.PrepMapExtra
import Kernel.Proofs.PrepMemoryRegs
import Kernel.Proofs.ProcRecoveryCountForms
import Kernel.Proofs.RandomRunDec

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

irq_rule X86Proofs.inc_r32_rex_step
irq_rule X86Proofs.dec_r32_rex_step
irq_rule X86Proofs.neg_r32_rex_step
irq_rule X86Proofs.not_r32_rex_step
irq_rule X86Proofs.not_r64_step

def unary32X (opcode rex m : UInt8)
    (f : StatusFlags → BitVec 32 → BitVec 32 × StatusFlags) : Form :=
  alu [rex,opcode,m] (rmReg rex m) 0 fun x _ =>
    f (StatusFlags.ofRFLAGS x.flags) ((x.reg (rmReg rex m)).setWidth 32)

def inc32X (rex m : UInt8) : Form :=
  unary32X 0xff rex m incSpec

theorem inc32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (inc32X rex m) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.inc_r32_rex_step s h rex m hr hm hu hc lo

theorem inc32X_local (rex m) : Local (inc32X rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

abbrev dec32 := RandomRun.dec32

def dec32X (rex m : UInt8) : Form :=
  unary32X 0xff rex m decSpec

theorem dec32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 1) : Verified (dec32X rex m) := by
  apply alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.dec_r32_rex_step s h rex m hr hm hu hc lo

theorem dec32X_local (rex m) : Local (dec32X rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

abbrev not32 := PrepMap.not32

theorem not32_ok (m : UInt8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 2) : Verified (not32 m) :=
  PrepMap.not32_ok m hm hu

theorem not32_local (m) : Local (not32 m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def not32X (rex m : UInt8) : Form :=
  assign [rex,0xf7,m] (rmReg rex m) fun x =>
    notSpec ((x.reg (rmReg rex m)).setWidth 32)

theorem not32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 2) : Verified (not32X rex m) := by
  apply assign_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.not_r32_rex_step s h rex m hr hm hu hc lo

theorem not32X_local (rex m) : Local (not32X rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def not64 (rex m : UInt8) : Form :=
  assign [rex,0xf7,m] (rmReg rex m) fun x =>
    notSpec (x.reg (rmReg rex m))

abbrev neg32 := PrepMemory.neg32

def neg32X (rex m : UInt8) : Form :=
  unary32X 0xf7 rex m (fun _ => negSpec)

abbrev neg64 := ProcRecovery.neg64

theorem neg64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 3) : Verified (neg64 rex m) :=
  ProcRecovery.neg64_ok rex m hr hm hu

theorem neg64_local (rex m) : Local (neg64 rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Kernel.Proofs.Direct.Form
