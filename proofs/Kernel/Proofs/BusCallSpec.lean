import Kernel.Proofs.UserAccessStackOp
import Kernel.Proofs.UserStepBusMovLoadAny
import X86Proofs.Instructions.Call.Triple

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false

def CallResult [Bindings] (i : Fin 16) (s : BusCpu) (A : AddressSpace)
    (ret target : Addr) : Prop :=
  ∃ t, X86.Machine.step s = some (.next t) ∧ fixedPart t = fixedPart s ∧ IRQ.Quiet t ∧
    t.RIP = target ∧ t.GPR = UserAccess.pushRegs s 64 ∧
    t.RFLAGS = s.RFLAGS ∧ t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧
    t.external.ram =
      (memStore (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) (pushAddr s) ret).ram ∧
    t.external.writesRev = s.external.writesRev ∧ t.external.status = s.external.status ∧
    ∃ ops : List (Addr × UInt8), t.external.storesRev = ops ++ s.external.storesRev ∧
      ∀ x ∈ ops, (c6iMetalLayout.slotRange i).contains x.1

def NearCall [Bindings] (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (s : BusCpu) (A : AddressSpace) (bytes : List UInt8) (len : Nat) (target : Addr) : Prop :=
  letI := userFetchModel live i
  IRQ.Armed s → UserRun.SlotBacked s.external.ram i → s.SS.is_stack = some true →
  s.CS.selector = 0x2b →
  @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP bytes) s →
  target.toNat < 2^47 →
  (∀ j < 8, IsMapped live ((pushAddr s).toNat + j)) →
  (∀ j < 8, A.vaToPa (pushAddr s + BitVec.ofNat 64 j) =
    some (slotByte i ((pushAddr s).toNat + j))) →
  CallResult i s A (BitVec.add s.RIP (BitVec.ofNat 64 len)) target

def CallRel32 [Bindings] (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (s : BusCpu) (A : AddressSpace) (disp : BitVec 32) : Prop :=
  NearCall live i s A (encodeCallRel32 disp) 5 (branchTarget s.RIP 5 (disp.signExtend 64))

def CallR64 [Bindings] (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (s : BusCpu) (A : AddressSpace) (bytes : List UInt8) (r : BitVec 5) : Prop :=
  NearCall live i s A bytes bytes.length ((Operand.reg r : Operand 64).read s)

def CallM64 [Bindings] (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (s : BusCpu) (A : AddressSpace) (pre : List UInt8) (am : AddrMode) : Prop :=
  let len := pre.length + 2 + am.tail.length
  let lin := am.addrAt s len
  let seg := if am.isStack = true then s.SS else s.DS
  seg.is_code.isSome → seg.is_64bit_mode_data_segment.isSome → seg.is_stack.isSome →
  (∀ j < 8, IsMapped live (lin.toNat + j)) →
  (∀ j < 8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
  NearCall live i s A (pre ++ encodeCallM64 am) len
    (memLoad (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) lin 64)

end Kernel.Proofs.Direct.UserStepBus
