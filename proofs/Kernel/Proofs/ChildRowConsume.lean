import Kernel.Proofs.ChildRowStore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (headOp countOp pauseWindow pauseLe)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {j k n t u : Nat} {b a c : PlatformState} {o : StepObs} {p : Fin 16}

theorem HeadStep.advance (h : HeadStep w e sig p n t (s t) (s (t+1)) o) :
    (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x20265b ∧
    (s t).cpu.GPR[12].toNat = (base p + 16).toNat ∧
    (s (t+1)).cpu.RIP = 0x202660 ∧ (s (t+1)).cpu.Event_Blocked.NMI_BLOCKED = false ∧
    Advance s p t n := by
  obtain ⟨_,_,_,step,reg,v,pos,le,cap⟩ := h
  exact headRetired step reg v pos le cap

theorem CountStep.lower (h : CountStep w e sig p n t (s t) (s (t+1)) o) :
    (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x202660 ∧
    (s t).cpu.GPR[12].toNat = (base p + 16).toNat ∧
    (s (t+1)).cpu.RIP = 0x202664 ∧ Lower s p t n := by
  obtain ⟨_,_,_,step,reg,len,le⟩ := h
  exact countRetired step reg len le

end Kernel.Proofs.Direct.ChildRow
