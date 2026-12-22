import Kernel.Proofs.AssemblyDecodeX87Even
import Kernel.Proofs.UserInstrFarReturnsIretReplay

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev iretCases (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then False else x ∈ [0xcf]

theorem iretCasesProved : UserInstr.Handles iretCases := by
  intro inst s i esc c ip x n j keep op d extra gdt ports mx hit
  cases esc with
  | true => exact hit.elim
  | false =>
    change x ∈ [0xcf] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst hit
    exact op.farReturns d extra gdt ports mx (by decide)

def afterIret : ByteMap := fun esc =>
  (afterX87Even esc).filter fun x => !(decide (iretCases esc x))

theorem afterIret_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterIret esc ↔ v ∈ afterX87Even esc ∧ ¬ iretCases esc v := by
  cases esc <;> simp [afterIret,iretCases]

theorem afterIret_maps :
    afterIret false = [0xd9,0xdb,0xdd,0xdf] ∧
    afterIret true = [0x00,0x01,0x02,0x03,0xae] := by
  unfold afterIret
  rw [afterX87Even_maps.1,afterX87Even_maps.2]
  decide +kernel

theorem LaterUser.stackToIret [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (PendingBytes afterStack i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterIret i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.stackToX87Even p).trans (src.narrowBytes p iretCasesProved afterIret_iff)

end Kernel.Proofs.Direct.Assembly.Slice
