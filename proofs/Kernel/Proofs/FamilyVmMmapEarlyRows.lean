import Kernel.Proofs.FamilyVmMmapEarlyPlan
import Kernel.Proofs.FamilyVmBrkRow
import Kernel.Proofs.NicAdminMacStrongSteps
import Kernel.Proofs.AssemblySliceRefusedTyped
import Kernel.Proofs.AssemblyStrongTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources RowWith StrongCosted
  AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j k n : Nat} {i : Fin 16} {ip : Addr} {a : PlatformState}

def MmapFixedLow (s : TraceStates) (j : Nat) : Prop :=
  regRsi (s j).cpu ≠ 0 ∧ (s j).cpu.GPR[10].setWidth 32 &&& 0x20#32 ≠ 0 ∧
    fixedOf (s j).cpu.GPR[10] ≠ 0 ∧ regRdi (s j).cpu >>> 33 = 0

def MmapMisaligned (s : TraceStates) (j : Nat) : Prop :=
  MmapFixedLow s j ∧ regRdi (s j).cpu <<< 52 ≠ 0

def MmapOutside (s : TraceStates) (j : Nat) : Prop :=
  MmapFixedLow s j ∧ regRdi (s j).cpu <<< 52 = 0 ∧
    (0xfffffffefc110000#64 + regRdi (s j).cpu).toNat < 0xfffffffffe110000

def MmapTooLong (s : TraceStates) (j : Nat) : Prop :=
  MmapFixedLow s j ∧ regRdi (s j).cpu <<< 52 = 0 ∧
    ¬ (0xfffffffefc110000#64 + regRdi (s j).cpu).toNat < (0xfffffffffe110000#64 : Addr).toNat ∧
    (0x102000000#64 - regRdi (s j).cpu + 0x1ef0000#64).toNat < (regRsi (s j).cpu).toNat

theorem entryArgs (ent : AtDispatchEntry w e sig b j i ip k a) :
    (view a).regs[7] = regRdi (traceWith e sig b j).cpu ∧
    (view a).regs[6] = regRsi (traceWith e sig b j).cpu ∧
    (view a).regs[10] = (traceWith e sig b j).cpu.GPR[10] := by
  have sa := Direct.SysTransition.saved_arguments (traceWith e sig b j).cpu ip
  refine ⟨?_,?_,?_⟩ <;> rw [ent.origin.regs]
  · exact sa.2.2.2.2.2.1
  · exact sa.2.2.2.2.1
  · exact sa.2.2.2.2.2.2.2.1

theorem entryFixed (ent : AtDispatchEntry w e sig b j i ip k a) (h : MmapFixedLow (traceWith e sig b) j) :
    FixedLow (view a) := by
  obtain ⟨di,si,fl⟩ := entryArgs ent
  exact ⟨by rw [si]; exact h.1,by rw [fl]; exact h.2.1,by rw [fl]; exact h.2.2.1,by rw [di]; exact h.2.2.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem einvalFree : einval ≠ KernelObjects.Dispatch.kBlock := by unfold einval; decide

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
