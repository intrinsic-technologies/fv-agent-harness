import Kernel.Proofs.FamilyVmTyped
import Kernel.Proofs.AssemblyRow
import Kernel.Proofs.FamilyVmBrkReady

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources AnswerStop)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds brkStart brkCur brkArea pageUp)
open Kernel.Proofs.Direct.ProcessRun (field_nat)
open SlotModel.UserAlloc.Brk (grows allowed oldTop newTop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {j k n : Nat} {i : Fin 16} {ip : Addr}

def BrkNoGrow (i : Fin 16) (s : TraceStates) (j : Nat) : Prop :=
  ¬ (((brkStart (s j).cpu.external i).toNat ≤ (regRdi (s j).cpu).toNat ∧
      (regRdi (s j).cpu).toNat ≤ 0x102000000) ∧
    (pageUp (brkCur (s j).cpu.external i)).toNat < (pageUp (regRdi (s j).cpu)).toNat)

theorem brkAreaInput {v : Fin 16} {p : Addr} (hp : brkArea v p) : Inputs p := by
  apply FsRun.Records.input
  have vl := v.isLt
  unfold brkArea Window at hp
  unfold FsRun.Records
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem entryGrows (ent : AtDispatchEntry w e sig b j i ip k a) :
    grows i (argView (view a)) ↔
      ((brkStart (traceWith e sig b j).cpu.external i).toNat ≤
          (regRdi (traceWith e sig b j).cpu).toNat ∧
        (regRdi (traceWith e sig b j).cpu).toNat ≤ 0x102000000) ∧
      (pageUp (brkCur (traceWith e sig b j).cpu.external i)).toNat <
        (pageUp (regRdi (traceWith e sig b j).cpu)).toNat := by
  have fr := ent.frame.mono (Q := brkArea i) fun _ h => brkAreaInput h
  have p1 := field_nat i (off := 0x2e8) (by decide)
  have p2 := field_nat i (off := 0x2f0) (by decide)
  have sl := i.isLt
  have st : brkStart a.cpu.external i = brkStart (traceWith e sig b j).cpu.external i :=
    fr.load ⟨by omega,by omega,fun q lo hi => by unfold brkArea Window; omega⟩
  have cu : brkCur a.cpu.external i = brkCur (traceWith e sig b j).cpu.external i :=
    fr.load ⟨by omega,by omega,fun q lo hi => by unfold brkArea Window; omega⟩
  have di : (argView (view a)).regs[6] = regRdi (traceWith e sig b j).cpu := by
    have h7 : (view a).regs[7] = regRdi (traceWith e sig b j).cpu := by
      rw [ent.origin.regs]
      exact (Direct.SysTransition.saved_arguments _ _).2.2.2.2.2.1
    simp [argView,View.put,h7]
  unfold grows allowed oldTop newTop
  rw [di]
  change (((brkStart a.cpu.external i).toNat ≤ _ ∧ _) ∧
    (pageUp (brkCur a.cpu.external i)).toNat < _) ↔ _
  rw [st,cu]

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
