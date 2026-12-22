import Kernel.Proofs.AssemblyDecodeSegments
import Kernel.Proofs.UserInstrX87Even

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev x87EvenCases (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then False else x ∈ [0xd8,0xda,0xdc,0xde]

theorem x87EvenCasesProved : UserInstr.Handles x87EvenCases := by
  intro inst s i esc c ip x n j keep op d extra gdt ports mx hit
  cases esc with
  | true => exact hit.elim
  | false => exact op.x87Even d extra gdt ports mx hit

def afterX87Even : ByteMap := fun esc =>
  (afterSegments esc).filter fun x => !(decide (x87EvenCases esc x))

theorem afterX87Even_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterX87Even esc ↔ v ∈ afterSegments esc ∧ ¬ x87EvenCases esc v := by
  cases esc <;> simp [afterX87Even,x87EvenCases]

theorem afterX87Even_maps :
    afterX87Even false = [0xcf,0xd9,0xdb,0xdd,0xdf] ∧
    afterX87Even true = [0x00,0x01,0x02,0x03,0xae] := by
  unfold afterX87Even
  rw [afterSegments_maps.1,afterSegments_maps.2]
  decide +kernel

theorem LaterUser.stackToX87Even [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (PendingBytes afterStack i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterX87Even i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.narrowBytes p segmentCasesProved afterSegments_iff).trans
    (src.narrowBytes p x87EvenCasesProved afterX87Even_iff)

end Kernel.Proofs.Direct.Assembly.Slice
