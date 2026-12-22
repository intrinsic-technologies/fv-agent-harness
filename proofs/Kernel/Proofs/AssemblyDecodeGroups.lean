import Kernel.Proofs.AssemblyDecodeArithmetic
import Kernel.Proofs.UserInstrGroupThree
import Kernel.Proofs.UserInstrGroupFive
import Kernel.Proofs.UserInstrPackedPairs
import Kernel.Proofs.UserInstrPackedShift
import Kernel.Proofs.UserInstrPackedMove
import Kernel.Proofs.UserInstrPackedShuffleDecode
import Kernel.Proofs.UserInstrFloatCompare

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

abbrev groupByte (x : BitVec 8) : Prop :=
  x ∈ [0xf6,0xf7] ∨ x ∈ [0xfe,0xff]

abbrev vectorGroupByte (x : BitVec 8) : Prop :=
  x ∈ [0x60,0x61,0x62,0x63,0x64,0x65,0x66,0x67,0x68,0x69,0x6a,0x6b,0x6c,0x6d,0x74,0x75,0x76] ∨
  x ∈ [0x71,0x72,0x73] ∨ x ∈ [0x6f,0x70,0x77] ∨ x ∈ [0xc4,0xc5,0xc6] ∨
  x ∈ [0x2c,0x2d,0x2e,0x2f]

def groupBytes (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then vectorGroupByte x else groupByte x

theorem groupBytesProved : UserInstr.Handles groupBytes := by
  intro inst s i esc c ip x n j keep op d extra gap _ mx hit
  cases esc
  · rcases (show groupByte x from hit) with three | tail
    · exact op.groupThree d extra three
    exact op.groupFourFive d extra gap tail
  rcases (show vectorGroupByte x from hit) with pairs | shift | moves | shuffle | fp
  · exact op.packedPairs d extra pairs
  · exact op.packedShift d extra shift
  · exact op.packedMove d extra moves
  · exact op.packedShuffle d extra shuffle
  exact op.floatCompare d extra mx fp

def afterGroups : ByteMap := fun esc =>
  (afterArithmetic esc).filter fun x =>
    if esc then !(decide (vectorGroupByte x)) else !(decide (groupByte x))

theorem afterGroups_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterGroups esc ↔ v ∈ afterArithmetic esc ∧ ¬ groupBytes esc v := by
  cases esc <;> simp [afterGroups,groupBytes]

theorem afterGroups_maps :
    afterGroups false = [0xca,0xcb,0xcf,0xd8,0xd9,0xda,0xdb,0xdc,0xdd,0xde,0xdf] ∧
    afterGroups true = [0x00,0x01,0x02,0x03,0x1e,0x51,0x52,0x53,0x58,0x59,0x5a,0x5b,0x5c,0x5d,
      0x5e,0x5f,0xa0,0xa1,0xa8,0xa9,0xae,0xb2,0xb4,0xb5,0xc2,0xc7,0xe6,0xf7] := by
  decide +kernel

theorem LaterUser.decodeGroups [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterGroups i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.decodeArithmetic p).trans (src.narrowBytes p groupBytesProved afterGroups_iff)

end Kernel.Proofs.Direct.Assembly.Slice
