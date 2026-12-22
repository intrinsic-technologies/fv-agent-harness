import Kernel.Proofs.UserStepBusMovLoadAny
import X86Proofs.Instructions.Imul.Generated.RMImm32.Triple

set_option autoImplicit false

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware

abbrev ImulLoadImm : Prop :=
  ∀ {live : JobChannel.Startup.Window.Present} {i : Fin 16} [inst : Bindings]
    (s : BusCpu) (A : AddressSpace) (rex : UInt8) (_ : RexWPrefix rex.toBitVec)
    (reg : BitVec 3) (am : AddrMode) (_ : am.Valid)
    (_ : rexX rex.toBitVec = am.rexX) (_ : rexB rex.toBitVec = am.rexB) (imm : BitVec 32),
    letI := @userFetchModel inst live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    (if am.isStack = true then s.SS else s.DS).is_code.isSome →
    (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome →
    (if am.isStack = true then s.SS else s.DS).is_stack.isSome →
    @CodeIn Uart.Bus _ (userLayout live i)
      (codeRange s.RIP (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm))) s →
    let lin := am.addrAt s (7 + am.tail.length)
    (∀ j < 8, IsMapped live (lin.toNat + j)) →
    (∀ j < 8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧
      @Effect.Holds Uart.Bus _ (userLayout live i)
        (imulR64M64Imm32Effect s.RIP (7 + am.tail.length)
          (gprNumber 0 (rexR rex.toBitVec) reg) am imm (viewOf A s)) s t

end Kernel.Proofs.Direct.UserStepBus
