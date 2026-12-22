import Kernel.Proofs.UserRunBitmap
import Kernel.Proofs.UserRunAccumulator
import Kernel.Proofs.UserAccessStackDecode
import Kernel.Proofs.UserInstrSimple
import Kernel.Proofs.RunServiceRingRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def stackByte (x : BitVec 8) : Prop :=
  (x ∈ UserInstr.stackPushRegs ∨ x ∈ UserInstr.stackPopRegs ∨ x = 0xc9) ∨ x = 0x68 ∨ x = 0x6a

def Remaining (i : Fin 16) (e : PlatformEnv) (a : PlatformState) : Prop :=
  letI : Bindings := bindAt e a
  let s := fetchInput (input e a)
  CanFetch e a ∧ UserInstr.DecoderState (bindAt e a) i s ∧ UserInstr.OperandState s ∧
    WordAt s.external.ram 0x1200018 0x00cf13000000ffff ∧
    UserInstr.PortBitmap s.external.ram ∧ FxState.ValidMXCSR s.MXCSR ∧
    ∃ esc ctx ip x n j keep, UserInstr.Opcode i s esc ctx ip x n j keep ∧
      x ∉ UserInstr.basicMap esc ∧ (esc = false → ¬ stackByte x ∧ x ∉ UserInstr.accumulatorPrimary)

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {i : Fin 16}

theorem AtUser.classify (src : AtUser w sig k i c)
    (atK : RunSecurity.At I w e sig b k c) (tables : TableFrame b c) :
    let a := raiseSignal (sig k) c
    (CanFetch e a → @UserInstr.PathReplay (bindAt e a) i (fetchInput (input e a))) ∨
      Remaining i e a := by
  let a := raiseSignal (sig k) c
  letI : Bindings := bindAt e a
  by_cases pass : CanFetch e a
  · obtain ⟨d,extra,gdt,ports,mx⟩ := src.decoderInputs atK tables
    rcases d.basic with done | ⟨esc,ctx,ip,x,n,j,keep,op,rest⟩
    · exact .inl (fun _ => done)
    by_cases stack : esc = false ∧ stackByte x
    · obtain ⟨rfl,reg | imm⟩ := stack
      · exact .inl (fun _ => (op.stackRegisters d extra reg).path)
      · exact .inl (fun _ => (op.stackImmediate d extra imm).path)
    by_cases acc : esc = false ∧ x ∈ UserInstr.accumulatorPrimary
    · obtain ⟨rfl,member⟩ := acc
      exact .inl (fun _ => op.accumulator d member)
    exact .inr ⟨pass,d,extra,gdt,ports,mx,esc,ctx,ip,x,n,j,keep,op,rest,
      fun h => ⟨fun hx => stack ⟨h,hx⟩,fun hx => acc ⟨h,hx⟩⟩⟩
  · exact .inl (fun yes => (pass yes).elim)

theorem AtUser.stepCases (src : AtUser w sig k i c)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (tables : TableFrame b c) :
    Step w e sig b k c i ∨ Remaining i e (raiseSignal (sig k) c) :=
  (src.classify (at_prefix p) tables).imp_left (src.step p)

theorem AtUser.checkCases (src : AtUser w sig k i c)
    (atK : RunSecurity.At I w e sig b k c) (tables : TableFrame b c) :
    Checked w e sig b k c i ∨ Remaining i e (raiseSignal (sig k) c) := by
  apply (src.classify atK tables).imp_left
  intro decoded
  letI : Bindings := bindAt e (raiseSignal (sig k) c)
  exact src.ready.toSource.checked atK src.conditions.prior fun pass => (decoded pass).strong

end Kernel.Proofs.Direct.UserRun
