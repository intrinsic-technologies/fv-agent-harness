import Kernel.Proofs.AssemblySliceCases
import Kernel.Proofs.PrepRamUserInstrPort
import Kernel.Proofs.PrepRamUserInstrBytes
import Kernel.Proofs.PrepRamUserInstrWide
import Kernel.Proofs.PrepRamUserInstrCmpsDecode
import Kernel.Proofs.PrepRamUserInstrScasDecode
import Kernel.Proofs.PrepRamUserInstrXlat
import Kernel.Proofs.UserInstrPrefetch
import Kernel.Proofs.UserInstrNop
import Kernel.Proofs.PrepMsrUserInstrBitDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 300000

def stringOrHintByte (esc : Bool) (v : BitVec 8) : Prop :=
  if esc then v ∈ [0x0d,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1f,0xa3,0xab,0xb3,0xbb] else
    v ∈ [0x6c,0x6d,0x6e,0x6f,0xa4,0xa5,0xa6,0xa7,0xaa,0xab,0xac,0xad,0xae,0xaf,0xd7]

theorem LaterUser.decodeStringsAndHints {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x : PlatformState} {k : Nat} {i : Fin 16}
    (p : Here w e sig b k x) (src : LaterUser w e sig b k x i)
    (rem : UserRun.Remaining i e (raiseSignal (sig k) x))
    (hit : let a := raiseSignal (sig k) x
           letI : Bindings := bindAt e a
           let s := UserRun.fetchInput (input e a)
           ∃ esc ctx ip v n j keep, UserInstr.Opcode i s esc ctx ip v n j keep ∧ stringOrHintByte esc v) :
    UserRun.Step w e sig b k x i := by
  letI : Bindings := bindAt e (raiseSignal (sig k) x)
  apply src.user.cpu.step p
  intro _
  obtain ⟨_,d,extra,_,ports,_,_⟩ := rem
  obtain ⟨esc,ctx,ip,v,n,j,keep,op,byte⟩ := hit
  cases esc with
  | true =>
    have member : v = 0x0d ∨ v = 0x18 ∨ v = 0x19 ∨ v = 0x1a ∨ v = 0x1b ∨ v = 0x1c ∨
        v = 0x1d ∨ v = 0x1f ∨ v = 0xa3 ∨ v = 0xab ∨ v = 0xb3 ∨ v = 0xbb := by
      unfold stringOrHintByte at byte
      simp only [↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at byte
      exact byte
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact op.prefetchW d extra
    · exact op.prefetch d extra
    · exact op.nopAliasesRun d (by simp [UserInstr.nopAliases])
    · exact op.nopAliasesRun d (by simp [UserInstr.nopAliases])
    · exact op.nopAliasesRun d (by simp [UserInstr.nopAliases])
    · exact op.nopAliasesRun d (by simp [UserInstr.nopAliases])
    · exact op.nopAliasesRun d (by simp [UserInstr.nopAliases])
    · exact op.nop1FRun d
    · exact UserInstr.BitForm.opA3 op d extra
    · exact UserInstr.BitForm.opAB op d extra
    · exact UserInstr.BitForm.opB3 op d extra
    · exact UserInstr.BitForm.opBB op d extra
  | false =>
    have member : v = 0x6c ∨ v = 0x6d ∨ v = 0x6e ∨ v = 0x6f ∨ v = 0xa4 ∨ v = 0xa5 ∨
        v = 0xa6 ∨ v = 0xa7 ∨ v = 0xaa ∨ v = 0xab ∨ v = 0xac ∨ v = 0xad ∨ v = 0xae ∨
        v = 0xaf ∨ v = 0xd7 := by
      unfold stringOrHintByte at byte
      simp only [Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at byte
      exact byte
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact UserInstr.Strings.portString op d ports (by simp)
    · exact UserInstr.Strings.portString op d ports (by simp)
    · exact UserInstr.Strings.portString op d ports (by simp)
    · exact UserInstr.Strings.portString op d ports (by simp)
    · exact UserInstr.Strings.movsb op d extra
    · exact UserInstr.Strings.movsWide op d extra
    · exact UserInstr.Strings.cmpsb op d extra
    · exact UserInstr.Strings.cmpsWide op d extra
    · exact UserInstr.Strings.stosb op d extra
    · exact UserInstr.Strings.stosWide op d extra
    · exact UserInstr.Strings.lodsb op d extra
    · exact UserInstr.Strings.lodsWide op d extra
    · exact UserInstr.Strings.scasb op d extra
    · exact UserInstr.Strings.scasWide op d extra
    · exact UserInstr.Strings.xlat op d extra

end Kernel.Proofs.Direct.Assembly.Slice
