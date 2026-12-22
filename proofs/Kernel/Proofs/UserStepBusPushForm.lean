import Kernel.Proofs.UserStepBusPush
import Kernel.Proofs.UserStepBusArmedNext
import X86Proofs.Instructions.Push.Step

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false

def PushR64 [Bindings] (live : JobChannel.Startup.Window.Present) (i : Fin 16) (s : BusCpu) (A : AddressSpace)
    (bytes : List UInt8) (r : BitVec 5) : Prop :=
  letI := userFetchModel live i
  IRQ.Armed s → UserRun.SlotBacked s.external.ram i → s.SS.is_stack = some true →
  s.CS.selector = 0x2b →
  @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP bytes) s →
  let slot := stackPtr s - BitVec.ofNat 64 8
  let v := (Operand.reg r : Operand 64).read s
  (∀ j < 8, IsMapped live (slot.toNat + j)) →
  (∀ j < 8, A.vaToPa (slot + BitVec.ofNat 64 j) = some (slotByte i (slot.toNat + j))) →
  ∃ t, X86.Machine.step s = some (.next t) ∧ fixedPart t = fixedPart s ∧ IRQ.Quiet t ∧
    t.RIP = BitVec.add s.RIP (BitVec.ofNat 64 bytes.length) ∧ t.GPR = UserAccess.pushRegs s 64 ∧
    t.RFLAGS = s.RFLAGS ∧ t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧
    t.external.ram = (memStore (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) slot v).ram ∧
    t.external.writesRev = s.external.writesRev ∧ t.external.status = s.external.status ∧
    ∃ ops : List (Addr × UInt8), t.external.storesRev = ops ++ s.external.storesRev ∧
      ∀ x ∈ ops, (c6iMetalLayout.slotRange i).contains x.1

end Kernel.Proofs.Direct.UserStepBus
