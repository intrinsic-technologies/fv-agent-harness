import Kernel.Proofs.UserStepBusMovStore
import X86Proofs.Instructions.Add.Operation
import X86Proofs.Instructions.Sub.Operation
import X86Proofs.Instructions.Inc.Operation

set_option autoImplicit false

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware

inductive WriteAlu where
  | add (reg : BitVec 3)
  | sub (reg : BitVec 3)
  | inc

def WriteAlu.bytes (op : WriteAlu) (rex : UInt8) (am : AddrMode) : List UInt8 :=
  match op with
  | .add reg => rex :: 0x01 :: am.modrm reg :: am.tail
  | .sub reg => rex :: 0x29 :: am.modrm reg :: am.tail
  | .inc => rex :: 0xff :: am.modrm 0 :: am.tail

def WriteAlu.result {σ : Type} [PhysicalMemory σ] (op : WriteAlu) (rex : UInt8)
    (s : X86.State σ) (x : BitVec 64) : BitVec 64 × StatusFlags :=
  match op with
  | .add reg => addSpec x ((Operand.reg (gprNumber 0 (rexR rex.toBitVec) reg) : Operand 64).read s)
  | .sub reg => subSpec x ((Operand.reg (gprNumber 0 (rexR rex.toBitVec) reg) : Operand 64).read s)
  | .inc => incSpec (StatusFlags.ofRFLAGS s.RFLAGS) x

def WriteAluBus : Prop :=
  ∀ [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16} (s : BusCpu) (A : AddressSpace)
    (op : WriteAlu) (rex : UInt8), RexWPrefix rex.toBitVec → ∀ (am : AddrMode),
    am.Valid → rexX rex.toBitVec = am.rexX → rexB rex.toBitVec = am.rexB →
    letI := userFetchModel (inst := inst) live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    (if am.isStack = true then s.SS else s.DS).is_code.isSome →
    (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome →
    (if am.isStack = true then s.SS else s.DS).is_stack.isSome →
    @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP (op.bytes rex am)) s →
    let lin := am.addrAt s (3 + am.tail.length)
    let mem := Kernel.Spec.Machine.View.mk (a := A) s.external.ram
    let out := op.result rex s (memLoad mem lin 64)
    (∀ j < 8, IsMapped live (lin.toNat + j)) →
    (∀ j < 8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    ∃ t, X86.Machine.step s = some (.next t) ∧ fixedPart t = fixedPart s ∧ IRQ.Quiet t ∧
      t.RIP = BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)) ∧ t.GPR = s.GPR ∧
      t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧ t.RFLAGS = out.2.store s.RFLAGS ∧
      t.external.ram = (memStore mem lin out.1).ram ∧
      t.external.writesRev = s.external.writesRev ∧ t.external.status = s.external.status ∧
      ∃ ops : List (Addr × UInt8), t.external.storesRev = ops ++ s.external.storesRev ∧
        ∀ x ∈ ops, (c6iMetalLayout.slotRange i).contains x.1

end Kernel.Proofs.Direct.UserStepBus
