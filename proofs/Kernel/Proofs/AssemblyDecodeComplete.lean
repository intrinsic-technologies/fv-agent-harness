import Kernel.Proofs.AssemblyDecodeSystem
import Kernel.Proofs.UserInstrX87Odd

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev x87OddCases (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then False else x ∈ [0xd9,0xdb,0xdd,0xdf]

theorem x87OddCasesProved : UserInstr.Handles x87OddCases := by
  intro inst s i esc c ip x n j keep op d extra gdt ports mx hit
  cases esc with
  | true => exact hit.elim
  | false =>
    change x ∈ [0xd9,0xdb,0xdd,0xdf] at hit
    exact op.x87Odd d extra gdt ports mx hit

def afterAll : ByteMap := fun esc =>
  (afterSystem esc).filter fun x => !(decide (x87OddCases esc x))

theorem afterAll_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterAll esc ↔ v ∈ afterSystem esc ∧ ¬ x87OddCases esc v := by
  cases esc <;> simp [afterAll,x87OddCases]

theorem afterAll_maps : afterAll false = [] ∧ afterAll true = [] := by
  unfold afterAll
  rw [afterSystem_maps.1,afterSystem_maps.2]
  decide +kernel

theorem afterAll_empty (esc : Bool) : afterAll esc = [] := by
  cases esc
  · exact afterAll_maps.1
  · exact afterAll_maps.2

theorem LaterUser.stackToAll [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (PendingBytes afterStack i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterAll i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.stackToSystem p).trans (src.narrowBytes p x87OddCasesProved afterAll_iff)

theorem familyDecode [Kernel.Proofs.NetworkConfig] : ∀ {w e sig b k x i}, Here w e sig b k x → LaterUser w e sig b k x i →
    PendingBytes afterStack i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i :=
  fun p src => (src.stackToAll p).mpr (LaterUser.decodeEmpty afterAll_empty)

end Kernel.Proofs.Direct.Assembly.Slice
