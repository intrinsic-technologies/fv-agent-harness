import Kernel.Proofs.UserStepBusMovStore

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped startVA)
open X86.UserProcess (CodeMap codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def storeValue {σ : Type} [PhysicalMemory σ] (s : X86.State σ) {n : Nat} :
    Operand n ⊕ BitVec n → BitVec n
  | .inl op => op.read s
  | .inr v => v

inductive StoreEncoding : AddrMode → Nat → List UInt8 → (n : Nat) → Operand n ⊕ BitVec n → Prop
  | mov_m8_r8_rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      StoreEncoding am (3 + am.tail.length)
        (rex :: 0x88 :: am.modrm reg :: am.tail) 8
        (.inl (.reg (gprNumber 0 (rexR rex.toBitVec) reg)))
  | mov_m32_r32_low (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
      StoreEncoding am (2 + am.tail.length)
        (0x89 :: am.modrm reg :: am.tail) 32
        (.inl (.reg (gprNumber 0 0 reg)))
  | mov_m32_imm32 (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32) :
      StoreEncoding am (6 + am.tail.length)
        (0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)) 32
        (.inr imm)
  | mov_m64_imm32 (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
      StoreEncoding am (7 + am.tail.length)
        (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)) 64
        (.inr (imm.signExtend 64))
  | mov_m8_r8_norex (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
      StoreEncoding am (2 + am.tail.length)
        (0x88 :: am.modrm reg :: am.tail) 8
        (.inl (.byteReg reg))
  | mov_m8_r8 (reg : BitVec 3) (hreg : reg.toNat < 4) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
      StoreEncoding am (2 + am.tail.length)
        (0x88 :: am.modrm reg :: am.tail) 8
        (.inl (.reg (gprNumber 0 0 reg)))
  | mov_m16_r16 (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
      StoreEncoding am (3 + am.tail.length)
        (0x66 :: 0x89 :: am.modrm reg :: am.tail) 16
        (.inl (.reg (gprNumber 0 0 reg)))
  | mov_m16_r16_rex (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      StoreEncoding am (4 + am.tail.length)
        (0x66 :: rex :: 0x89 :: am.modrm reg :: am.tail) 16
        (.inl (.reg (gprNumber 0 (rexR rex.toBitVec) reg)))
  | mov_m32_r32 (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
      StoreEncoding am (3 + am.tail.length)
        (rex :: 0x89 :: am.modrm reg :: am.tail) 32
        (.inl (.reg (gprNumber 0 (rexR rex.toBitVec) reg)))
  | mov_m8_imm8 (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 8) :
      StoreEncoding am (3 + am.tail.length)
        (0xC6 :: am.modrm 0 :: (am.tail ++ immBytes 8 imm)) 8
        (.inr imm)
  | mov_m8_imm8_rex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 8) :
      StoreEncoding am (4 + am.tail.length)
        (rex :: 0xC6 :: am.modrm 0 :: (am.tail ++ immBytes 8 imm)) 8
        (.inr imm)
  | mov_m16_imm16 (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 16) :
      StoreEncoding am (5 + am.tail.length)
        (0x66 :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 16 imm)) 16
        (.inr imm)
  | mov_m16_imm16_rex (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 16) :
      StoreEncoding am (6 + am.tail.length)
        (0x66 :: rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 16 imm)) 16
        (.inr imm)
  | mov_m32_imm32_rex (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
      (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32) :
      StoreEncoding am (7 + am.tail.length)
        (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)) 32
        (.inr imm)

def StoreForm [Bindings] (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (s : BusCpu) (A : AddressSpace) (bytes : List UInt8) (am : AddrMode) (len : Nat)
    {n : Nat} (v : BitVec n) : Prop :=
  letI := userFetchModel live i
  IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
  (if am.isStack = true then s.SS else s.DS).is_code.isSome →
  (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome →
  (if am.isStack = true then s.SS else s.DS).is_stack.isSome →
  @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP bytes) s →
  let lin := am.addrAt s len
  (∀ j < n / 8, IsMapped live (lin.toNat + j)) →
  (∀ j < n / 8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
  ∃ t, X86.Machine.step s = some (.next t) ∧ fixedPart t = fixedPart s ∧ IRQ.Quiet t ∧
    t.RIP = BitVec.add s.RIP (BitVec.ofNat 64 len) ∧ t.GPR = s.GPR ∧
    t.RFLAGS = s.RFLAGS ∧ t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧
    t.external.ram = (memStore (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) lin v).ram ∧
    t.external.writesRev = s.external.writesRev ∧ t.external.status = s.external.status ∧
    ∃ ops : List (Addr × UInt8), t.external.storesRev = ops ++ s.external.storesRev ∧
      ∀ x ∈ ops, (c6iMetalLayout.slotRange i).contains x.1

def StoreForms : Prop :=
  ∀ [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16}
    (s : BusCpu) (A : AddressSpace) {am : AddrMode} {len : Nat} {bytes : List UInt8}
    {n : Nat} {src : Operand n ⊕ BitVec n},
    StoreEncoding am len bytes n src → @StoreForm inst live i s A bytes am len n (storeValue s src)

end Kernel.Proofs.Direct.UserStepBus
