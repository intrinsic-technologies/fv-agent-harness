import Kernel.Proofs.ColdGuardFillSimdBinary

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Fx (Action)
set_option autoImplicit false
set_option maxHeartbeats 250000

def selector (both : Bool) :=
  if both then Select_Legacy_1_Opcode_D4 else Select_Legacy_1_Opcode_D1

def missing (both : Bool) :=
  if both then "disabled decoder capability: CPUID_SSE2 and CPUID_MMX"
  else "disabled decoder capability: CPUID_MMX"

variable [inst : Bindings]

def Binary.selectMode (f : Binary) (both : Bool) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) : Action Unit := do
  let md := b[7:6]
  let reg := b[5:3]
  let rm := b[2:0]
  let choice ← selector both c (← In_64Bit_Mode) (← CPUID_MMX) (← CPUID_SSE2) b
  if choice == 1 then
    f.mmMem (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -1 then
    Unimplemented_Feature (missing both) false true
    return ()
  if choice == 2 then
    f.mmReg (← Std.Bits.Add_int (n := 64) ip 2) c reg rm
    return ()
  if choice == -2 then
    Unimplemented_Feature (missing both) false true
    return ()
  if choice == 3 then
    f.xxMem (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -3 then
    Unimplemented_Feature "disabled decoder capability: CPUID_SSE2" false true
    return ()
  if choice == 4 then
    f.xxReg (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -4 then
    Unimplemented_Feature "disabled decoder capability: CPUID_SSE2" false true
    return ()
  Unimplemented_Feature "unselected instruction form" false true

def Binary.decodeMode (f : Binary) (both : Bool) : Addr → Instruction_Context → Action Unit :=
  getMod (f.selectMode both)

end Kernel.Proofs.Direct.UserInstr.Packed
