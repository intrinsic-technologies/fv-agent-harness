import Kernel.Proofs.UserStepBusMovLoadBus
import X86Proofs.Instructions.Call.Triple

set_option autoImplicit false
namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware

def RetC3 : Prop :=
  ∀ [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16} (s : BusCpu) (A : AddressSpace),
    letI := @userFetchModel inst live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i → s.SS.is_stack = some true →
    s.SS.is_code.isSome → s.SS.is_64bit_mode_data_segment.isSome →
    @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP [0xC3]) s →
    (∀ j < 8, IsMapped live ((stackPtr s).toNat + j)) →
    (∀ j < 8, A.vaToPa (stackPtr s + BitVec.ofNat 64 j) =
      some (slotByte i ((stackPtr s).toNat + j))) →
    (stackTop (viewOf A s)).toNat < 2^47 →
    ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧
      t.RFLAGS = s.RFLAGS ∧ t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧ t.external = s.external ∧
      @Effect.Holds Uart.Bus _ (userLayout live i) (retEffect (viewOf A s)) s t

end Kernel.Proofs.Direct.UserStepBus
