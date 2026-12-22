import Kernel.Proofs.AssemblySliceCases
import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserAccessStack
import Kernel.Proofs.PrepMsrUserInstrFlagStack
import Kernel.Proofs.PrepMsrUserInstrPorts
import Kernel.Proofs.PrepNmiUserInstrDirect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 300000

def transferByte (esc : Bool) (v : BitVec 8) : Prop :=
  if esc then v ∈ UserInstr.movesEscape else
    v ∈ UserInstr.movesPrimary ∨ v ∈ UserInstr.stackPrimary ∨ v ∈ UserInstr.flagStackPrimary ∨
      v ∈ UserInstr.nearPrimary ∨ v ∈ UserInstr.portPrimary

theorem LaterUser.decodeTransfer {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i)
    (rem : UserRun.Remaining i e (raiseSignal (sig k) x))
    (hit : let a := raiseSignal (sig k) x
           letI : Bindings := bindAt e a
           let s := UserRun.fetchInput (input e a)
           ∃ esc ctx ip v n j keep, UserInstr.Opcode i s esc ctx ip v n j keep ∧ transferByte esc v) :
    UserRun.Step w e sig b k x i := by
  letI : Bindings := bindAt e (raiseSignal (sig k) x)
  apply src.user.cpu.step p
  intro _
  obtain ⟨_,d,extra,_,ports,_,_⟩ := rem
  obtain ⟨esc,ctx,ip,v,n,j,keep,op,byte⟩ := hit
  cases esc with
  | true =>
    have member : v ∈ (if true then UserInstr.movesEscape else UserInstr.movesPrimary) := by
      unfold transferByte at byte
      simp only [↓reduceIte] at byte ⊢
      exact byte
    exact op.moves d extra member
  | false =>
    have cases : v ∈ UserInstr.movesPrimary ∨ v ∈ UserInstr.stackPrimary ∨
        v ∈ UserInstr.flagStackPrimary ∨ v ∈ UserInstr.nearPrimary ∨ v ∈ UserInstr.portPrimary := by
      unfold transferByte at byte
      simp only [Bool.false_eq_true,↓reduceIte] at byte
      exact byte
    rcases cases with moves | stack | flags | near | port
    · have member : v ∈ (if false then UserInstr.movesEscape else UserInstr.movesPrimary) := by
        simp only [Bool.false_eq_true,↓reduceIte]
        exact moves
      exact op.moves d extra member
    · exact op.stack d extra stack
    · exact op.flagStack d extra flags
    · exact op.nearPrimary d extra near
    · exact op.ports d extra ports port

end Kernel.Proofs.Direct.Assembly.Slice
