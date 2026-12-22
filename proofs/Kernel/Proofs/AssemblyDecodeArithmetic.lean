import Kernel.Proofs.AssemblyDecodeNarrow
import Kernel.Proofs.UserRunAluSource
import Kernel.Proofs.UserInstrAluDest
import Kernel.Proofs.UserInstrGroupOne
import Kernel.Proofs.PrepCopySimd
import Kernel.Proofs.UserInstrFloatLogic
import Kernel.Proofs.ColdGuardFillSimdPacked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

abbrev aluByte (x : BitVec 8) : Prop :=
  x ∈ UserInstr.aluSourcePrimary ∨
  x ∈ [0x00,0x01,0x08,0x09,0x10,0x11,0x18,0x19,0x20,0x21,0x28,0x29,0x30,0x31] ∨
  x ∈ [0x80,0x81,0x83]

abbrev parallelByte (x : BitVec 8) : Prop :=
  x ∈ [0x10,0x11,0x12,0x14,0x15,0x16,0x28,0x29,0x2a,0x7f] ∨
  x ∈ [0x54,0x55,0x56,0x57] ∨ (x ∈ UserInstr.fxPacked ∧ x ≠ 0xe6 ∧ x ≠ 0xf7)

def arithmeticBytes (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then parallelByte x else aluByte x

omit [Kernel.Proofs.NetworkConfig] in
theorem arithmeticBytesProved : UserInstr.Handles arithmeticBytes := by
  intro inst s i esc c ip x n j keep op d extra _ _ _ hit
  cases esc
  · rcases (show aluByte x from hit) with src | dest | imm
    · exact op.aluSource d extra src
    · exact op.aluDestination d extra dest
    exact op.groupOne d extra imm
  rcases (show parallelByte x from hit) with moves | logic | ints
  · exact op.vectorMoves d extra moves
  · exact op.floatLogic d extra logic
  exact op.packedSubset d extra ints

def afterArithmetic : ByteMap := fun esc =>
  (afterOperands esc).filter fun x =>
    if esc then !(decide (parallelByte x)) else !(decide (aluByte x))

omit [Kernel.Proofs.NetworkConfig] in
theorem afterArithmetic_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterArithmetic esc ↔ v ∈ afterOperands esc ∧ ¬ arithmeticBytes esc v := by
  cases esc <;> simp [afterArithmetic,arithmeticBytes]
  grind only

theorem LaterUser.decodeArithmetic {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterArithmetic i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.decodeOperands p).trans (src.narrowBytes p arithmeticBytesProved afterArithmetic_iff)

end Kernel.Proofs.Direct.Assembly.Slice
