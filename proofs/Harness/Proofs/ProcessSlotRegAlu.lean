import Harness.Proofs.ProcessSlotForm

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

inductive RegAlu : List UInt8 → Bool → Prop where
  | sub_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x29, modrm] false
  | sub_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegAlu [0x29, modrm] false
  | sub_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x29, modrm] false
  | cmp_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x39, modrm] false
  | cmp_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegAlu [0x39, modrm] false
  | cmp_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x39, modrm] false
  | add_r64_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x01, modrm] false
  | add_r32_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegAlu [0x01, modrm] false
  | add_r32_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x01, modrm] false
  | sub_r64_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
      RegAlu (rex :: 0x83 :: modrm :: immBytes 8 imm) false
  | sub_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 5) :
      RegAlu (0x83 :: modrm :: immBytes 8 imm) false
  | sub_r32_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
      RegAlu (rex :: 0x83 :: modrm :: immBytes 8 imm) false
  | cmp_r64_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
      RegAlu (rex :: 0x83 :: modrm :: immBytes 8 imm) false
  | cmp_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 7) :
      RegAlu (0x83 :: modrm :: immBytes 8 imm) false
  | cmp_r32_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
      RegAlu (rex :: 0x83 :: modrm :: immBytes 8 imm) false
  | add_r64_imm8 (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegAlu (rex :: 0x83 :: modrm :: immBytes 8 imm) false
  | add_r32_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 0) :
      RegAlu (0x83 :: modrm :: immBytes 8 imm) false
  | add_r32_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegAlu (rex :: 0x83 :: modrm :: immBytes 8 imm) false
  | sub_r64_imm32 (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
      RegAlu (rex :: 0x81 :: modrm :: immBytes 32 imm) false
  | sub_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 5) :
      RegAlu (0x81 :: modrm :: immBytes 32 imm) false
  | sub_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 5) :
      RegAlu (rex :: 0x81 :: modrm :: immBytes 32 imm) false
  | cmp_r64_imm32 (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
      RegAlu (rex :: 0x81 :: modrm :: immBytes 32 imm) false
  | cmp_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 7) :
      RegAlu (0x81 :: modrm :: immBytes 32 imm) false
  | cmp_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
      RegAlu (rex :: 0x81 :: modrm :: immBytes 32 imm) false
  | add_r64_imm32 (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegAlu (rex :: 0x81 :: modrm :: immBytes 32 imm) false
  | add_r32_imm32 (modrm : UInt8) (imm : BitVec 32) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 0) :
      RegAlu (0x81 :: modrm :: immBytes 32 imm) false
  | add_r32_imm32_rex (rex modrm : UInt8) (imm : BitVec 32) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegAlu (rex :: 0x81 :: modrm :: immBytes 32 imm) false
  | sub_rax_imm32 (rex : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) :
      RegAlu (rex :: 0x2D :: immBytes 32 imm) false
  | sub_eax_imm32 (imm : BitVec 32) :
      RegAlu (0x2D :: immBytes 32 imm) false
  | cmp_rax_imm32 (rex : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) :
      RegAlu (rex :: 0x3D :: immBytes 32 imm) false
  | cmp_eax_imm32 (imm : BitVec 32) :
      RegAlu (0x3D :: immBytes 32 imm) false
  | add_rax_imm32 (rex : UInt8) (imm : BitVec 32) (hrex : RexWPrefix rex.toBitVec) :
      RegAlu (rex :: 0x05 :: immBytes 32 imm) false
  | add_eax_imm32 (imm : BitVec 32) :
      RegAlu (0x05 :: immBytes 32 imm) false
  | inc_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 0) :
      RegAlu [rex, 0xFF, modrm] true
  | inc_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegAlu [0xFF, modrm] true
  | inc_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 0) :
      RegAlu [rex, 0xFF, modrm] true
  | dec_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 1) :
      RegAlu [rex, 0xFF, modrm] true
  | dec_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 1) :
      RegAlu [0xFF, modrm] true
  | dec_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 1) :
      RegAlu [rex, 0xFF, modrm] true
  | sub_r64_r64_rev (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x2B, modrm] false
  | sub_r32_r32_rev (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegAlu [0x2B, modrm] false
  | sub_r32_r32_rev_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x2B, modrm] false
  | cmp_r64_r64_rev (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x3B, modrm] false
  | cmp_r32_r32_rev (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegAlu [0x3B, modrm] false
  | cmp_r32_r32_rev_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x3B, modrm] false
  | add_r64_r64_rev (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x03, modrm] false
  | add_r32_r32_rev (modrm : UInt8) (hmod : modrmMod modrm = 3) :
      RegAlu [0x03, modrm] false
  | add_r32_r32_rev_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x03, modrm] false
  | cmp_r16_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 7) :
      RegAlu (0x66 :: 0x83 :: modrm :: immBytes 8 imm) false
  | cmp_r16_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexNoWPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
      RegAlu (0x66 :: rex :: 0x83 :: modrm :: immBytes 8 imm) false
  | neg_r64 (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 3) :
      RegAlu [rex, 0xF7, modrm] false
  | neg_r32 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3) :
      RegAlu [0xF7, modrm] false
  | neg_r32_rex (rex modrm : UInt8) (hrex : RexNoWPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 3) :
      RegAlu [rex, 0xF7, modrm] false
  | cmp_r8_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg8 : (modrmReg modrm).toNat < 4)
      (hrm8 : (modrmRm modrm).toNat < 4) :
      RegAlu [0x38, modrm] false
  | cmp_r8_r8_rex (rex modrm : UInt8) (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3) :
      RegAlu [rex, 0x38, modrm] false
  | neg_r8 (modrm : UInt8) (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 3)
      (hrm8 : (modrmRm modrm).toNat < 4) :
      RegAlu [0xF6, modrm] false
  | neg_r8_rex (rex modrm : UInt8) (hrex : RexPrefix rex.toBitVec) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 3) :
      RegAlu [rex, 0xF6, modrm] false
  | cmp_r8_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 7) (hrm8 : (modrmRm modrm).toNat < 4) :
      RegAlu (0x80 :: modrm :: immBytes 8 imm) false
  | cmp_r8_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 7) :
      RegAlu (rex :: 0x80 :: modrm :: immBytes 8 imm) false
  | add_r8_imm8 (modrm : UInt8) (imm : BitVec 8) (hmod : modrmMod modrm = 3)
      (hreg : modrmReg modrm = 0) (hrm8 : (modrmRm modrm).toNat < 4) :
      RegAlu (0x80 :: modrm :: immBytes 8 imm) false
  | add_r8_imm8_rex (rex modrm : UInt8) (imm : BitVec 8) (hrex : RexPrefix rex.toBitVec)
      (hmod : modrmMod modrm = 3) (hreg : modrmReg modrm = 0) :
      RegAlu (rex :: 0x80 :: modrm :: immBytes 8 imm) false
  | cmp_al_imm8 (imm : BitVec 8) :
      RegAlu (0x3C :: immBytes 8 imm) false

def regAluFlags (keepCF : Bool) (known : Nat → Bool) : Nat → Bool
  | 0 => if keepCF then known 0 else true
  | 2 | 4 | 6 | 7 | 11 => true
  | 10 => known 10
  | _ => false

def RegAluSteps : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    {bytes : List UInt8} {keepCF : Bool},
    RegAlu bytes keepCF →
    Kernel.Spec.Guarantees.Booted pin w e b →
    CoveredPrefix e sig b (j+1) →
    User (traceWith e sig b) j p →
    UserStep e sig (traceWith e sig b) p j →
    ((steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event) →
    ExecClear (traceWith e sig b j).cpu →
    WindowMapped live p (traceWith e sig b j).cpu.external →
    @Harness.Spec.Controller.SlotReadyToStep guest _ _ s →
    Agree p known s (traceWith e sig b j) →
    CodeAt s bytes → stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p (regAluFlags keepCF known) t (traceWith e sig b (j+1))

def regAluForm {home : Window.Home} {live : Window.Present} (_guest _phys : Bindings)
    (known : Nat → Bool) (_s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  ∃ keepCF, RegAlu bytes keepCF ∧ ∀ i, Tracked next i → regAluFlags keepCF known i = true

def RegAluTransport : Prop := SlotTransportFor regAluForm

end Harness.Proofs.ProcessSlotTransport
