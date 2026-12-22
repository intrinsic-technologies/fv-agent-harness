import Kernel.Proofs.UserStepBusPop
import Kernel.Proofs.UserStepBusArmedNext
import X86Proofs.Instructions.Pop.Step

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false

def PopR64 [Bindings] (live : JobChannel.Startup.Window.Present) (i : Fin 16) (s : BusCpu) (A : AddressSpace)
    (bytes : List UInt8) (r : BitVec 5) : Prop :=
  letI := userFetchModel live i
  IRQ.Armed s → UserRun.SlotBacked s.external.ram i → s.SS.is_stack = some true →
  s.SS.is_code.isSome → s.SS.is_64bit_mode_data_segment.isSome →
  @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP bytes) s →
  (∀ j < 8, IsMapped live ((stackPtr s).toNat + j)) →
  (∀ j < 8, A.vaToPa (stackPtr s + BitVec.ofNat 64 j) =
    some (slotByte i ((stackPtr s).toNat + j))) →
  let v := memLoad (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) (stackPtr s) 64
  ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧ fixedPart t = fixedPart s ∧
    t.RIP = BitVec.add s.RIP (BitVec.ofNat 64 bytes.length) ∧
    t.RFLAGS = s.RFLAGS ∧ t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧ t.external = s.external ∧
    t.GPR = ((Operand.reg r : Operand 64).write
      ((Operand.reg 4 : Operand 64).write s (stackPtr s + BitVec.ofNat 64 8)) v).GPR

end Kernel.Proofs.Direct.UserStepBus
