import Kernel.Proofs.AssemblyDecodeBits
import Kernel.Proofs.UserRunAluImmediate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def throughAccumulator (esc : Bool) (x : BitVec 8) : Prop :=
  throughBits esc x ∨ (esc = false ∧ x ∈ UserInstr.aluImmPrimary)

omit [Kernel.Proofs.NetworkConfig] in
theorem throughAccumulatorProved : UserInstr.Handles throughAccumulator := by
  refine throughBitsProved.union (g := fun esc x => esc = false ∧ x ∈ UserInstr.aluImmPrimary) ?_
  intro inst s i esc c ip x n j keep op d _ _ _ _ hit
  obtain ⟨rfl,member⟩ := hit
  exact op.aluImmediate d member

def primaryRest : List (BitVec 8) :=
  [0x00,0x01,0x02,0x03,0x08,0x09,0x0a,0x0b,0x10,0x11,0x12,0x13,0x18,0x19,
   0x1a,0x1b,0x20,0x21,0x22,0x23,0x28,0x29,0x2a,0x2b,0x30,0x31,0x32,0x33,
   0x38,0x39,0x3a,0x3b,0x80,0x81,0x83,0x84,0x85,0xa0,0xa1,0xa2,0xa3,0xc0,
   0xc1,0xca,0xcb,0xcf,0xd0,0xd1,0xd2,0xd3,0xd8,0xd9,0xda,0xdb,0xdc,0xdd,
   0xde,0xdf,0xf6,0xf7,0xfe,0xff]

def escapeRest : List (BitVec 8) :=
  [0x00,0x01,0x02,0x03,0x10,0x11,0x12,0x14,0x15,0x16,0x1e,0x28,0x29,0x2a,
   0x2c,0x2d,0x2e,0x2f,0x51,0x52,0x53,0x54,0x55,0x56,0x57,0x58,0x59,0x5a,
   0x5b,0x5c,0x5d,0x5e,0x5f,0x60,0x61,0x62,0x63,0x64,0x65,0x66,0x67,0x68,
   0x69,0x6a,0x6b,0x6c,0x6d,0x6e,0x6f,0x70,0x71,0x72,0x73,0x74,0x75,0x76,
   0x77,0x7e,0x7f,0xa0,0xa1,0xa8,0xa9,0xae,0xb0,0xb1,0xb2,0xb4,0xb5,0xc0,
   0xc1,0xc2,0xc4,0xc5,0xc6,0xc7,0xd1,0xd2,0xd3,0xd4,0xd5,0xd6,0xd7,0xd8,
   0xd9,0xda,0xdb,0xdc,0xdd,0xde,0xdf,0xe0,0xe1,0xe2,0xe3,0xe4,0xe5,0xe6,
   0xe7,0xe8,0xe9,0xea,0xeb,0xec,0xed,0xee,0xef,0xf1,0xf2,0xf3,0xf4,0xf5,
   0xf6,0xf7,0xf8,0xf9,0xfa,0xfb,0xfc,0xfd,0xfe]

def opcodeRest (esc : Bool) := if esc then escapeRest else primaryRest

omit [Kernel.Proofs.NetworkConfig] in
set_option synthInstance.maxSize 1024 in
theorem opcodeRest_iff (esc : Bool) (x : BitVec 8) :
    x ∈ opcodeRest esc ↔
      x ∉ UserInstr.basicMap esc ∧
      (esc = false → ¬ UserRun.stackByte x ∧ x ∉ UserInstr.accumulatorPrimary) ∧
      ¬ transferByte esc x ∧ ¬ stringOrHintByte esc x ∧ ¬ segmentVectorByte esc x ∧
      ¬ throughAccumulator esc x := by
  suffices ∀ i : Fin 256, let x : BitVec 8 := ⟨i⟩;
    x ∈ opcodeRest esc ↔
      x ∉ UserInstr.basicMap esc ∧
      (esc = false → ¬ UserRun.stackByte x ∧ x ∉ UserInstr.accumulatorPrimary) ∧
      ¬ transferByte esc x ∧ ¬ stringOrHintByte esc x ∧ ¬ segmentVectorByte esc x ∧
      ¬ throughAccumulator esc x from this x.toFin
  cases esc <;>
    simp only [UserRun.stackByte,transferByte,stringOrHintByte,segmentVectorByte,
      throughAccumulator,throughBits,conditionsAndMultiply,UserInstr.conditionByte,multiplyByte,
      immediateOrShift, Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,false_and,
      true_and,false_or,or_false,false_implies,forall_const] <;>
    decide +kernel

def MapRemaining (i : Fin 16) (e : PlatformEnv) (a : PlatformState) : Prop :=
  letI : Bindings := bindAt e a
  let s := UserRun.fetchInput (input e a)
  UserRun.CanFetch e a ∧ UserInstr.DecoderState (bindAt e a) i s ∧ UserInstr.OperandState s ∧
    WordAt s.external.ram 0x1200018 0x00cf13000000ffff ∧
    UserInstr.PortBitmap s.external.ram ∧ FxState.ValidMXCSR s.MXCSR ∧
    ∃ esc ctx ip v n j keep, UserInstr.Opcode i s esc ctx ip v n j keep ∧ v ∈ opcodeRest esc

theorem LaterUser.decodeMap {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (MapRemaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) := by
  rw [src.outsideIff p throughAccumulatorProved]
  simp only [MapRemaining,OutsideFamily,opcodeRest_iff]

end Kernel.Proofs.Direct.Assembly.Slice
