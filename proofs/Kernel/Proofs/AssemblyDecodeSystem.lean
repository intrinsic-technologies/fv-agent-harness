import Kernel.Proofs.AssemblyDecodeControl
import Kernel.Proofs.UserInstrSystemGroup

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev systemCases (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then x ∈ [0x00,0x01,0x02,0x03] else False

theorem systemCasesProved : UserInstr.Handles systemCases := by
  intro inst s i esc c ip x n j keep op d extra gdt ports mx hit
  cases esc with
  | false => exact hit.elim
  | true =>
    change x ∈ [0x00,0x01,0x02,0x03] at hit
    exact op.systemGroup d extra gdt ports mx (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit ⊢
      rcases hit with h | h | h | h <;> simp [h])

def afterSystem : ByteMap := fun esc =>
  (afterControl esc).filter fun x => !(decide (systemCases esc x))

theorem afterSystem_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterSystem esc ↔ v ∈ afterControl esc ∧ ¬ systemCases esc v := by
  cases esc <;> simp [afterSystem,systemCases]

theorem afterSystem_maps :
    afterSystem false = [0xd9,0xdb,0xdd,0xdf] ∧ afterSystem true = [] := by
  unfold afterSystem
  rw [afterControl_maps.1,afterControl_maps.2]
  decide +kernel

theorem LaterUser.stackToSystem [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (PendingBytes afterStack i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterSystem i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.stackToControl p).trans (src.narrowBytes p systemCasesProved afterSystem_iff)

end Kernel.Proofs.Direct.Assembly.Slice
