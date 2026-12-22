import Kernel.Proofs.UserStepBusMovLoadAny
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Generated.R8M8.Triple

set_option autoImplicit false

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware

inductive LoadForm : List UInt8 → AddrMode → Nat → (n : Nat) → BitVec 5 →
    (BitVec n → BitVec 64 → BitVec 64) → Prop where
  | r32Low (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
      LoadForm (0x8B :: am.modrm reg :: am.tail) am (2 + am.tail.length) 32
        (gprNumber 0 0 reg) (mergeGPR 32)
  | r8Rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      LoadForm (rex :: 0x8A :: am.modrm reg :: am.tail) am (3 + am.tail.length) 8
        (gprNumber 0 (rexR rex.toBitVec) reg) (mergeGPR 8)
  | r32Rex (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      LoadForm (rex :: 0x8B :: am.modrm reg :: am.tail) am (3 + am.tail.length) 32
        (gprNumber 0 (rexR rex.toBitVec) reg) (mergeGPR 32)
  | r8 (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
      LoadForm (0x8A :: am.modrm reg :: am.tail) am (2 + am.tail.length) 8
        (byteRegGpr reg) (mergeByteReg reg)
  | r16 (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
      LoadForm (0x66 :: 0x8B :: am.modrm reg :: am.tail) am (3 + am.tail.length) 16
        (gprNumber 0 0 reg) (mergeGPR 16)
  | r16Rex (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
      (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      LoadForm (0x66 :: rex :: 0x8B :: am.modrm reg :: am.tail) am (4 + am.tail.length) 16
        (gprNumber 0 (rexR rex.toBitVec) reg) (mergeGPR 16)

def loadFormEffect {σ : Type} [PhysicalMemory σ] (ip : BitVec 64) (am : AddrMode)
    (len n : Nat) (dst : BitVec 5) (update : BitVec n → BitVec 64 → BitVec 64)
    (s : X86.State σ) : X86Proofs.Effect :=
  let next := ip + BitVec.ofNat 64 len
  let value := memLoad s.external (am.addr s next) n
  { rip := next
    writes := [⟨(Operand.reg dst : Operand 64), update value s.GPR[gprIndex dst]⟩] }

def LoadBusForms : Prop :=
  ∀ [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16}
    (s : BusCpu) (A : AddressSpace) {bytes : List UInt8} {am : AddrMode} {len n : Nat}
    {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64},
    LoadForm bytes am len n dst update →
    letI := @userFetchModel inst live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    (if am.isStack = true then s.SS else s.DS).is_code.isSome →
    (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome →
    (if am.isStack = true then s.SS else s.DS).is_stack.isSome →
    @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP bytes) s →
    let lin := am.addrAt s len
    (∀ j < n / 8, IsMapped live (lin.toNat + j)) →
    (∀ j < n / 8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧
      @Effect.Holds Uart.Bus _ (userLayout live i)
        (loadFormEffect s.RIP am len n dst update (viewOf A s)) s t

end Kernel.Proofs.Direct.UserStepBus
