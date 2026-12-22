import Kernel.Proofs.AssemblyDecodeStack
import Kernel.Proofs.UserInstrSegmentForms

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev segmentCases (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then x ∈ [0xb2,0xb4,0xb5] else False

theorem segmentCasesProved : UserInstr.Handles segmentCases := by
  intro inst s i esc c ip x n j keep op d extra gdt ports mx hit
  cases esc with
  | false => exact hit.elim
  | true =>
    change x ∈ [0xb2,0xb4,0xb5] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    exact op.segmentForms d extra gdt ports mx (by rcases hit with rfl|rfl|rfl <;> decide)

def afterSegments : ByteMap := fun esc =>
  (afterStack esc).filter fun x => !(decide (segmentCases esc x))

theorem afterSegments_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterSegments esc ↔ v ∈ afterStack esc ∧ ¬ segmentCases esc v := by
  cases esc <;> simp [afterSegments,segmentCases]

theorem afterSegments_maps :
    afterSegments false = [0xcf,0xd8,0xd9,0xda,0xdb,0xdc,0xdd,0xde,0xdf] ∧
    afterSegments true = [0x00,0x01,0x02,0x03,0xae] := by
  unfold afterSegments
  rw [afterStack_maps.1,afterStack_maps.2]
  decide +kernel

theorem LaterUser.decodeEmpty [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16} {bytes : ByteMap}
    (empty : ∀ esc, bytes esc = []) :
    PendingBytes bytes i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i := by
  intro pending
  obtain ⟨_,_,_,_,_,_,esc,_,_,v,_,_,_,_,hit⟩ := pending
  rw [empty esc] at hit
  cases hit

end Kernel.Proofs.Direct.Assembly.Slice
