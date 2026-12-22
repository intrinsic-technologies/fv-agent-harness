import Kernel.Proofs.AssemblyDecodeGroups
import Kernel.Proofs.UserInstrFloatArithmeticBasic
import Kernel.Proofs.UserInstrFloatConvert
import Kernel.Proofs.UserInstrFloatSelect
import Kernel.Proofs.UserInstrControlMemoryMask

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev vectorByte (x : BitVec 8) : Prop :=
  x ∈ [0x51,0x58,0x59,0x5c,0x5e] ∨ x ∈ [0x5a,0x5b,0xe6] ∨
  x ∈ [0x5d,0x5f,0xc2] ∨ x ∈ [0xf7]

theorem vectorBytesProved : UserInstr.Handles (fun esc x => esc = true ∧ vectorByte x) := by
  intro inst s i esc c ip x n j keep op d extra gdt ports mx hit
  obtain ⟨rfl,kind⟩ := hit
  rcases kind with arith | conv | sel | mask
  · exact op.floatArithmeticBasic d extra arith
  · exact op.floatConvert d extra gdt ports mx conv
  · exact op.floatSelect d extra gdt ports mx sel
  exact op.maskStore d extra mask

def afterVectors : ByteMap := fun esc =>
  if esc then (afterGroups true).filter fun x => !(decide (vectorByte x))
  else afterGroups false

theorem afterVectors_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterVectors esc ↔ v ∈ afterGroups esc ∧ ¬ (esc = true ∧ vectorByte v) := by
  cases esc <;> simp [afterVectors]

theorem afterVectors_maps :
    afterVectors false = [0xca,0xcb,0xcf,0xd8,0xd9,0xda,0xdb,0xdc,0xdd,0xde,0xdf] ∧
    afterVectors true = [0x00,0x01,0x02,0x03,0x1e,0x52,0x53,0xa0,0xa1,0xa8,0xa9,
      0xae,0xb2,0xb4,0xb5,0xc7] := by
  refine ⟨afterGroups_maps.1,?_⟩
  unfold afterVectors
  rw [afterGroups_maps.2]
  decide +kernel

theorem LaterUser.decodeVectors [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterVectors i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.decodeGroups p).trans (src.narrowBytes p vectorBytesProved afterVectors_iff)

end Kernel.Proofs.Direct.Assembly.Slice
