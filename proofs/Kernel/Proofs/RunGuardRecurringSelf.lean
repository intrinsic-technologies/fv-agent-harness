import Kernel.Proofs.RunGuardRecurringScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Commons)
open Assembly.Slice (PeerFrame PeerState PeerReply)
open Schedule (Logged StartDetail)
open SlotModel (KernelChecked)
open SlotModel.Schedule (ScanFrame SameSlot OutsideScan StartupBytes offStack InstallBytes)
open SlotModel.SysTransition (FastSelection current_load)
open ProcessRun (field_load field_nat lm)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {j k l n cost : Nat} {i : Fin 16} {ip : Addr}

theorem scanPeerFrame (frame : ScanFrame w e sig l x y) (v : Fin 16) :
    PeerFrame v x.cpu.external y.cpu.external := by
  refine ⟨frame.held v,frame.frame.mono ?_,?_⟩
  · intro a ha
    have h := StartupBytes.context (i := v) (p := a) (.inr (.inl ha))
    have out := h.2.1
    unfold offStack Window at out
    exact ⟨h.1,by unfold Window; omega⟩
  intro off word
  have area := InstallBytes.field v (off := off) (len := 8) (by omega)
  apply frame.frame.load
  refine ⟨area.1,area.2.1,?_⟩
  intro a lo hi
  have h := area.2.2 a lo hi
  rw [field_nat v (by omega : off ≤ 912)] at lo hi
  exact ⟨h.1.1,by unfold Window; omega⟩

theorem scanEdge {o : StepObs} (step : Logged e sig (KernelChecked w e sig) k x y o) :
    RunEdge w e sig k x y o := by
  have start : Logged e sig (StartDetail w e sig) k x y o :=
    ⟨⟨.kernel step.1.1,step.1.2⟩,step.2⟩
  exact (start.startTick x).step

end Kernel.Proofs.Direct.RunGuardCold
