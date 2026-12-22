import Kernel.Proofs.HighCopyIngressNetRxPaired

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.RunService (GuardedCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k h : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {va cap : Addr} {m : Ram}

theorem RxCopyTick.guarded (hw : valid w)
    (tick : RxCopyTick w e sig b j h pkt live va cap m k a c o) :
    GuardedCpu w e sig k a c o := by
  have step := tick.visit.1.trace
  have log := tick.before
  have nic : EgressRun.NicFrame w e sig k a := by
    apply RunService.cpu_frame log.cpu
    intro p v hit hp
    have bound := RunSecurity.nic_bound hw hp
    obtain ⟨_,_,access,_⟩ := step.journal hit
      (by unfold StackOnly.Workspace; omega) (by rw [InterruptFrame.inside]; omega)
    have := UserState.slot_high (userByteAddress_in_slot access)
    omega
  refine ⟨⟨step.priv.1,tick.secure.1.live.quiet.2.2,?_,.high step.trace ?_⟩,
    nic,log.cpu,log.skip.flag⟩
  · obtain ⟨_,ret,fr⟩ := nic
    exact ⟨_,ret,fr.mono fun _ hp => .inl hp⟩
  · rintro p v ⟨_,_,access,_⟩
    have := UserState.slot_high (userByteAddress_in_slot access)
    unfold NicBar.ConfigBytes Window
    omega

end Kernel.Proofs.Direct.SlotModel.NetRow
