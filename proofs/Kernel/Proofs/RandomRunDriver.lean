import Kernel.Proofs.RandomRunCopy
import Kernel.Proofs.RunServiceReturn
import Kernel.Proofs.SysTransitionSchedule

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF procTF_nat)
open Kernel.Proofs.Direct.RandomRun (protectedByReturn protectedByCall outsideBuffer capped capped_bound)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin OutsideCall raxCell rax_nat)
open Kernel.Proofs.Direct.RunService (DriverWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i u : Fin 16} {k j n : Nat} {s : TraceStates}
  {ip p va raw : Addr} {x y : View} {m r : Ram}

def KeptInput (i : Fin 16) (p : Addr) : Prop :=
  Inputs p ∧ OutsideCall i p ∧ protectedByReturn i 4096 p

theorem KeptInput.returned (h : KeptInput i p) (len : Addr) :
    protectedByReturn i (capped len) p := by
  obtain ⟨_,_,⟨stack,key,buffer⟩,slot⟩ := h
  refine ⟨⟨stack,key,?_⟩,slot⟩
  have := capped_bound len
  unfold outsideBuffer Window at *
  omega

end Kernel.Proofs.Direct.SlotModel.RandomRun
