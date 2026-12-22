import Kernel.Proofs.AssemblyDecodeSplit
import Kernel.Proofs.UserInstrFamilies
import Kernel.Proofs.UserRunDecodeMultiply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def OutsideFamily (f : Bool → BitVec 8 → Prop) (i : Fin 16) (e : PlatformEnv)
    (a : PlatformState) : Prop :=
  letI : Bindings := bindAt e a
  let s := UserRun.fetchInput (input e a)
  UserRun.CanFetch e a ∧ UserInstr.DecoderState (bindAt e a) i s ∧ UserInstr.OperandState s ∧
    WordAt s.external.ram 0x1200018 0x00cf13000000ffff ∧
    UserInstr.PortBitmap s.external.ram ∧ FxState.ValidMXCSR s.MXCSR ∧
    ∃ esc ctx ip v n j keep, UserInstr.Opcode i s esc ctx ip v n j keep ∧
      v ∉ UserInstr.basicMap esc ∧
      (esc = false → ¬ UserRun.stackByte v ∧ v ∉ UserInstr.accumulatorPrimary) ∧
      ¬ transferByte esc v ∧ ¬ stringOrHintByte esc v ∧ ¬ segmentVectorByte esc v ∧ ¬ f esc v

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
  {k : Nat} {i : Fin 16} {f : Bool → BitVec 8 → Prop}

theorem LaterUser.outsideIff (p : Here w e sig b k x) (src : LaterUser w e sig b k x i)
    (proved : UserInstr.Handles f) :
    (UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) ↔
    (OutsideFamily f i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i) := by
  letI : Bindings := bindAt e (raiseSignal (sig k) x)
  apply (src.decodeIff p).trans
  constructor
  · intro solve rest
    obtain ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,basic,old,tr,str,seg,_⟩ := rest
    exact solve ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,basic,old,tr,str,seg⟩
  intro solve rest
  obtain ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,basic,old,tr,str,seg⟩ := rest
  by_cases hit : f esc v
  · exact src.user.cpu.step p fun _ => proved op d extra gdt ports mx hit
  exact solve ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,v,n,j,keep,op,basic,old,tr,str,seg,hit⟩

def conditionsAndMultiply (esc : Bool) (v : BitVec 8) : Prop :=
  UserInstr.conditionByte esc v ∨ multiplyByte esc v

omit [Kernel.Proofs.NetworkConfig] in
theorem conditionsAndMultiplyProved : UserInstr.Handles conditionsAndMultiply := by
  refine UserInstr.Handles.conditions.union (g := multiplyByte) ?_
  intro inst s i esc c ip x n j keep op d extra _ _ _ hit
  exact op.multiply d extra hit

end Kernel.Proofs.Direct.Assembly.Slice
