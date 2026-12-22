import Kernel.Proofs.AssemblyDecodeTransfer
import Kernel.Proofs.AssemblyDecodeStrings
import Kernel.Proofs.UserRunDecodeMod

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def ResidualOpcode (i : Fin 16) (e : PlatformEnv) (a : PlatformState) : Prop :=
  letI : Bindings := bindAt e a
  let s := UserRun.fetchInput (input e a)
  UserRun.CanFetch e a ∧ UserInstr.DecoderState (bindAt e a) i s ∧ UserInstr.OperandState s ∧
    WordAt s.external.ram 0x1200018 0x00cf13000000ffff ∧
    UserInstr.PortBitmap s.external.ram ∧ FxState.ValidMXCSR s.MXCSR ∧
    ∃ esc ctx ip v n j keep, UserInstr.Opcode i s esc ctx ip v n j keep ∧
      v ∉ UserInstr.basicMap esc ∧
      (esc = false → ¬ UserRun.stackByte v ∧ v ∉ UserInstr.accumulatorPrimary) ∧
      ¬ transferByte esc v ∧ ¬ stringOrHintByte esc v ∧ ¬ segmentVectorByte esc v

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {i : Fin 16}

theorem LaterUser.decodeSplit (p : Here w e sig b k x) (src : LaterUser w e sig b k x i)
    (rem : UserRun.Remaining i e (raiseSignal (sig k) x)) :
    UserRun.Step w e sig b k x i ∨ ResidualOpcode i e (raiseSignal (sig k) x) := by
  letI : Bindings := bindAt e (raiseSignal (sig k) x)
  obtain ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,basic,old⟩ := rem
  have full : UserRun.Remaining i e (raiseSignal (sig k) x) :=
    ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,basic,old⟩
  by_cases transfer : transferByte esc v
  · exact .inl (src.decodeTransfer p full ⟨esc,ctx,ip,v,n,j,keep,op,transfer⟩)
  by_cases other : stringOrHintByte esc v
  · exact .inl (src.decodeStringsAndHints p full ⟨esc,ctx,ip,v,n,j,keep,op,other⟩)
  by_cases seg : segmentVectorByte esc v
  · exact .inl (src.decodeSegmentVector p full ⟨esc,ctx,ip,v,n,j,keep,op,seg⟩)
  exact .inr ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,basic,old,transfer,other,seg⟩

theorem LaterUser.decodeIff (p : Here w e sig b k x) (src : LaterUser w e sig b k x i) :
    (UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (ResidualOpcode i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) := by
  constructor
  · intro solve rest
    letI : Bindings := bindAt e (raiseSignal (sig k) x)
    obtain ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,basic,old,_⟩ := rest
    exact solve ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,basic,old⟩
  · intro solve rem
    exact (src.decodeSplit p rem).elim id solve

end Kernel.Proofs.Direct.Assembly.Slice
