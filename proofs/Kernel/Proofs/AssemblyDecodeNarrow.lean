import Kernel.Proofs.AssemblyDecodeMap
import Kernel.Proofs.UserInstrCompareExchange
import Kernel.Proofs.UserInstrGroupTwo
import Kernel.Proofs.UserInstrMoffs
import Kernel.Proofs.UserInstrVectorMoveDecode

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

abbrev ByteMap := Bool → List (BitVec 8)

def PendingBytes (bytes : ByteMap) (i : Fin 16) (e : PlatformEnv) (a : PlatformState) : Prop :=
  letI : Bindings := bindAt e a
  let s := UserRun.fetchInput (input e a)
  UserRun.CanFetch e a ∧ UserInstr.DecoderState (bindAt e a) i s ∧ UserInstr.OperandState s ∧
    WordAt s.external.ram 0x1200018 0x00cf13000000ffff ∧
    UserInstr.PortBitmap s.external.ram ∧ FxState.ValidMXCSR s.MXCSR ∧
    ∃ esc ctx ip v n j keep, UserInstr.Opcode i s esc ctx ip v n j keep ∧ v ∈ bytes esc

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {i : Fin 16}

theorem LaterUser.narrowBytes (p : Here w e sig b k x) (src : LaterUser w e sig b k x i)
    {before after : ByteMap} {family : Bool → BitVec 8 → Prop}
    (ok : UserInstr.Handles family)
    (split : ∀ esc v, v ∈ after esc ↔ v ∈ before esc ∧ ¬ family esc v) :
    (PendingBytes before i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes after i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) := by
  letI : Bindings := bindAt e (raiseSignal (sig k) x)
  constructor
  · intro solve rest
    obtain ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,hit⟩ := rest
    exact solve ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,((split esc v).mp hit).1⟩
  intro solve rest
  obtain ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,hit⟩ := rest
  by_cases done : family esc v
  · exact src.user.cpu.step p fun _ => ok op d extra gdt ports mx done
  exact solve ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,(split esc v).mpr ⟨hit,done⟩⟩

def operandBytes (esc : Bool) (x : BitVec 8) : Prop :=
  if esc then x ∈ [0xb0,0xb1,0xc0,0xc1] ∨ x ∈ [0x6e,0x7e]
  else x ∈ [0xc0,0xc1,0xd0,0xd1,0xd2,0xd3] ∨ x ∈ [0xa0,0xa1,0xa2,0xa3]

omit [Kernel.Proofs.NetworkConfig] in
theorem operandBytesProved : UserInstr.Handles operandBytes := by
  intro inst s i esc c ip x n j keep op d extra _ _ _ hit
  cases esc
  · rcases (show x ∈ [0xc0,0xc1,0xd0,0xd1,0xd2,0xd3] ∨ x ∈ [0xa0,0xa1,0xa2,0xa3] from hit)
      with shift | moffs
    · exact op.groupTwo d extra shift
    exact op.moffs d extra moffs
  rcases (show x ∈ [0xb0,0xb1,0xc0,0xc1] ∨ x ∈ [0x6e,0x7e] from hit) with rmw | transfer
  · exact op.compareExchange d extra rmw
  exact op.vectorTransfer d extra transfer

def afterOperands : ByteMap := fun esc =>
  (opcodeRest esc).filter fun v => !(decide (v ∈ if esc then
    [0xb0,0xb1,0xc0,0xc1,0x6e,0x7e] else
    [0xc0,0xc1,0xd0,0xd1,0xd2,0xd3,0xa0,0xa1,0xa2,0xa3]))

omit [Kernel.Proofs.NetworkConfig] in
theorem afterOperands_iff (esc : Bool) (v : BitVec 8) :
    v ∈ afterOperands esc ↔ v ∈ opcodeRest esc ∧ ¬ operandBytes esc v := by
  cases esc <;> simp [afterOperands,operandBytes,or_assoc]

theorem LaterUser.decodeOperands (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (PendingBytes afterOperands i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) :=
  (src.decodeMap p).trans (src.narrowBytes p operandBytesProved afterOperands_iff)

end Kernel.Proofs.Direct.Assembly.Slice
