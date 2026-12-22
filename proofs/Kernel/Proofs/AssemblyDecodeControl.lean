import Kernel.Proofs.AssemblyDecodeIret
import Kernel.Proofs.UserInstrControlMemoryUnion

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev controlCases (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then x ∈ [0xae] else False

theorem controlCasesProved : UserInstr.Handles controlCases := by
  intro inst s i esc c ip x n j keep op d extra gdt ports mx hit
  cases esc with
  | false => exact hit.elim
  | true =>
    change x ∈ [0xae] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst hit
    exact op.controlMemory d extra gdt ports mx (by decide)

def afterControl : ByteMap := fun esc =>
  (afterIret esc).filter fun x => !(decide (controlCases esc x))

theorem afterControl_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterControl esc ↔ v ∈ afterIret esc ∧ ¬ controlCases esc v := by
  cases esc <;> simp [afterControl,controlCases]

theorem afterControl_maps :
    afterControl false = [0xd9,0xdb,0xdd,0xdf] ∧
    afterControl true = [0x00,0x01,0x02,0x03] := by
  unfold afterControl
  rw [afterIret_maps.1,afterIret_maps.2]
  decide +kernel

theorem LaterUser.stackToControl [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (PendingBytes afterStack i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterControl i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.stackToIret p).trans (src.narrowBytes p controlCasesProved afterControl_iff)

end Kernel.Proofs.Direct.Assembly.Slice
