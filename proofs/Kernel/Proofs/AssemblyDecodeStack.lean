import Kernel.Proofs.AssemblyDecodeVectors
import Kernel.Proofs.UserInstrFloatArithmetic
import Kernel.Proofs.UserInstrFarReturnsRet
import Kernel.Proofs.UserInstrControlMemoryExchange
import Kernel.Proofs.UserInstrSystemGroupEndbr
import Kernel.Proofs.UserInstrSegmentFormsStack

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev stackCases (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then x = 0x1e ∨ x ∈ [0xa0,0xa1,0xa8,0xa9] ∨ x ∈ [0xc7] ∨ x ∈ [0x52,0x53]
  else x ∈ [0xca,0xcb]

theorem stackCasesProved : UserInstr.Handles stackCases := by
  intro inst s i esc c ip x n j keep op d extra gdt ports mx hit
  cases esc with
  | false => exact op.farReturnsRet d extra gdt hit
  | true =>
    change x = 0x1e ∨ x ∈ [0xa0,0xa1,0xa8,0xa9] ∨ x ∈ [0xc7] ∨ x ∈ [0x52,0x53] at hit
    rcases hit with rfl | seg | exchange | approx
    · exact op.endbrGroup d
    · exact op.segmentStack d extra gdt seg
    · exact op.groupExchange d extra exchange
    simp only [List.mem_cons,List.not_mem_nil,or_false] at approx
    rcases approx with rfl | rfl <;> exact op.floatArithmetic d extra gdt ports mx (by decide)

def afterStack : ByteMap := fun esc =>
  (afterVectors esc).filter fun x => !(decide (stackCases esc x))

theorem afterStack_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterStack esc ↔ v ∈ afterVectors esc ∧ ¬ stackCases esc v := by
  cases esc <;> simp [afterStack,stackCases]

theorem afterStack_maps :
    afterStack false = [0xcf,0xd8,0xd9,0xda,0xdb,0xdc,0xdd,0xde,0xdf] ∧
    afterStack true = [0x00,0x01,0x02,0x03,0xae,0xb2,0xb4,0xb5] := by
  unfold afterStack
  rw [afterVectors_maps.1,afterVectors_maps.2]
  decide +kernel

theorem LaterUser.decodeStack [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterStack i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.decodeVectors p).trans (src.narrowBytes p stackCasesProved afterStack_iff)

end Kernel.Proofs.Direct.Assembly.Slice
