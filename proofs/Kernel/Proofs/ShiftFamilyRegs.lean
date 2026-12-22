import Kernel.Proofs.ShiftFamilyUnary
import Kernel.Proofs.ShiftFamilyCounts

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

theorem dec_bits {n : Nat} (old : StatusFlags) (x : BitVec n) :
    (decSpec old x).1 = x - 1 := rfl

theorem dec_ne_zero {n : Nat} (old : StatusFlags) (x : BitVec n) :
    condHolds 5 (decSpec old x).2 = !(x - 1 == 0) := rfl

theorem neg_bits {n : Nat} (x : BitVec n) : (negSpec x).1 = -x := rfl

theorem shl_bits {n : Nat} (old : StatusFlags) (of af : Bool) (c : Nat) (x : BitVec n) :
    (shlSpec old of af c x).1 = x <<< c := rfl

theorem shl_zero_flags {n : Nat} (old : StatusFlags) (of af : Bool) (x : BitVec n) :
    (shlSpec old of af 0 x).2 = old := rfl

theorem shr_bits {n : Nat} (old : StatusFlags) (of af : Bool) (c : Nat) (x : BitVec n) :
    (shrSpec old of af c x).1 = x >>> c := rfl

theorem shr_zero_flags {n : Nat} (old : StatusFlags) (of af : Bool) (x : BitVec n) :
    (shrSpec old of af 0 x).2 = old := rfl

theorem sar_bits {n : Nat} (old : StatusFlags) (of af : Bool) (c : Nat) (x : BitVec n) :
    (sarSpec old of af c x).1 = x.sshiftRight c := rfl

theorem sar_zero_flags {n : Nat} (old : StatusFlags) (of af : Bool) (x : BitVec n) :
    (sarSpec old of af 0 x).2 = old := rfl

theorem rol_bits {n : Nat} (old : StatusFlags) (of : Bool) (c : Nat) (x : BitVec n) :
    (rolSpec old of c x).1 = x.rotateLeft c := rfl

theorem rol_zero_flags {n : Nat} (old : StatusFlags) (of : Bool) (x : BitVec n) :
    (rolSpec old of 0 x).2 = old := rfl

theorem ror_bits {n : Nat} (old : StatusFlags) (of : Bool) (c : Nat) (x : BitVec n) :
    (rorSpec old of c x).1 = x.rotateRight c := rfl

theorem ror_zero_flags {n : Nat} (old : StatusFlags) (of : Bool) (x : BitVec n) :
    (rorSpec old of 0 x).2 = old := rfl

theorem rotateLeft_width {n : Nat} (x : BitVec n) : x.rotateLeft n = x := by
  rw [← BitVec.rotateLeft_mod_eq_rotateLeft,Nat.mod_self]
  exact X86Proofs.rotateLeft_zero x

theorem rotateRight_width {n : Nat} (x : BitVec n) : x.rotateRight n = x := by
  rw [← BitVec.rotateRight_mod_eq_rotateRight,Nat.mod_self]
  exact X86Proofs.rotateRight_zero x

end Kernel.Proofs.Direct.Form

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs

macro "shift_family_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (reg_step $site with [
    Form.shl32,PrepPci.shl32,Form.shl32X,Form.shl64,Form.shr32,Form.shr32X,
    Form.rol32,RandomRun.rol32,Form.rol32X,RandomRun.rol32X,Form.rol64,
    Form.ror32,Form.ror32X,Form.ror64,Form.sar32,Form.sar32X,Form.sar64,UserMap.sar64,
    Form.shl8,PrepParams.byteAlu,Form.shiftOne32,Form.shiftOne32X,Form.shiftOne64,
    Form.shiftByCL32,Form.shiftByCL32X,Form.shiftByCL64,Form.rolCL64,Form.shiftCL,
    Form.shrCL32,RandomRun.shrCL32,Form.ShiftKind.fixed,Form.ShiftKind.byCL,
    Form.ShiftKind.result,Form.shl_bits,Form.shr_bits,Form.sar_bits,Form.rol_bits,Form.ror_bits,
    Form.shl_zero_flags,Form.shr_zero_flags,Form.sar_zero_flags,Form.rol_zero_flags,
    Form.ror_zero_flags,Form.rotateLeft_width,Form.rotateRight_width,
    Form.unary32X,Form.inc32X,Form.dec32,RandomRun.dec32,
    Form.dec32X,Form.dec64,Form.dec_bits,Form.dec_ne_zero,Form.neg32,PrepMemory.neg32,
    Form.neg32X,Form.neg64,ProcRecovery.neg64,Form.neg_bits,
    Form.not32,PrepMap.not32,Form.not32X,Form.not64,notSpec,$facts,*]))

end Kernel.Proofs.Direct
