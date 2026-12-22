import Kernel.Proofs.ScheduleRunPeerFrame
import Kernel.Proofs.FlowCertAssemblyControllerPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

open SlotModel.SysTransition (PidVisit PidFresh slotNum)
open SlotModel.Schedule (stateWord modeAddr successor owner)
open ProcessRun (fieldAddr field field_load lm)
open RunGuardCold (FirstStop adminPath)
variable {j t n : Nat} {ip entry sp : Addr} {v : Fin 16}

open Direct.Schedule (Logged ChangeDetail)
open SlotModel.Schedule (PeerChanged peer_plan scanFirst RunAt ChangeBytes HeldBytes)
open SlotModel.SysTransition (FastResult ExitRecord)
variable {c a : PlatformState} {u : Nat} {ret addr f : Addr}

theorem PeerFrame.change {a : Fin 16} (out : PeerChanged w e sig i v ret addr t y c)
    (ne : a ≠ i) : PeerFrame a y.cpu.external c.cpu.external :=
  ⟨out.held a,out.frame.mono fun _ hp => ChangeBytes.context ne (.inr (.inl hp)),
    out.controlWord a⟩

theorem PeerImage.change (img : PeerImage y.cpu.external i)
    (out : PeerChanged w e sig i v ret addr t y c) : PeerImage c.cpu.external i := by
  refine ⟨(out.controlWord i 728 (.inl rfl)).trans img.root,?_,out.saved⟩
  rw [out.controlWord i 736 (.inr rfl)]
  exact img.fsLow

end Kernel.Proofs.Direct.Assembly.Slice
