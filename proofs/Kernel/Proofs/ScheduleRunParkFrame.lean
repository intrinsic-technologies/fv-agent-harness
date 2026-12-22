import Kernel.Proofs.ScheduleRunWaitingFrame
import Kernel.Proofs.UserFaultCheckedSwitchReturn
import Kernel.Proofs.SysTransitionRetryWrite
import Kernel.Proofs.UserFaultCheckedSwitchDispatch

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Assembly.Slice (PeerFrame)
open SlotModel.Schedule (retrySp RetryOutside HeldBytes stateWord owner IdleOutside)
open SlotModel.SysTransition (RestoreRoot rootAddr)
open SlotModel.FaultDispatch (RetryAway)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000

def ParkOutside (p : Addr) : Prop := Inputs p ∧ ¬ Window 0x123fea0 168 p

namespace ParkOutside
variable {m d : Ram} {p : Addr} {u : Option (Fin 16)}

theorem dispatch (idle : Bool) (hp : ParkOutside p) : RetryAway (retrySp idle) p := by
  refine ⟨hp.1,?_⟩
  have := hp.2
  cases idle
  · change ¬ Window 0x123fec0 16 p
    unfold Window at this ⊢
    omega
  · change ¬ Window 0x123fea0 16 p
    unfold Window at this ⊢
    omega

theorem retry (idle : Bool) (hp : ParkOutside p) : RetryOutside idle p := by
  refine ⟨hp.1,?_⟩
  have := hp.2
  cases idle
  · change ¬ Window 0x123fec8 24 p
    unfold Window at this ⊢
    omega
  · change ¬ Window 0x123fea8 24 p
    unfold Window at this ⊢
    omega

theorem idle (hp : ParkOutside p) : IdleOutside p := by
  have := hp.2
  exact ⟨hp.1,by unfold Window at *; omega⟩

theorem held {v : Fin 16} (hp : HeldBytes v p) : ParkOutside p := by
  have := hp.offStack
  exact ⟨hp.input,by unfold Window; omega⟩

theorem records (fr : Frame ParkOutside m d) : Frame FsRun.Records m d := by
  apply fr.mono
  intro q hp
  refine ⟨hp.input,?_⟩
  unfold FsRun.Records at hp
  unfold Window
  omega

theorem driver (fr : Frame ParkOutside m d) : Frame RunService.DriverWord m d := by
  apply fr.mono
  intro q hp
  have := hp.range
  exact ⟨hp.input,by unfold Window; omega⟩

theorem ownerWord (fr : Frame ParkOutside m d) : owner d = owner m := by
  apply (records fr).load (a := 0x20d1f8) (n := 32)
  exact ⟨by decide,by decide,fun _ lo hi =>
    ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩

theorem peer (fr : Frame ParkOutside m d) (v : Fin 16) : PeerFrame v m d := by
  refine ⟨fr.mono (fun _ hp => held hp),fr.mono ?_,?_⟩
  · intro q hp
    have bounds := FxState.Save.region_bounds v hp
    exact ⟨SlotModel.Workspace.input (.inl ⟨Nat.le_trans (by decide) bounds.1,bounds.2⟩),
      by unfold Window; omega⟩
  intro off word
  apply (records fr).load
  unfold Inside
  rw [ProcessRun.field_nat v (by omega : off ≤ 912)]
  unfold FsRun.Records
  exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩

theorem state (fr : Frame ParkOutside m d) (v : Fin 16) : stateWord d v = stateWord m v :=
  (peer fr v).state

theorem restore (fr : Frame ParkOutside m d) (root : RestoreRoot m u)
    (image : UserState.Image d) : RestoreRoot d u := by
  refine root.carry (records fr) ?_ ?_ (Schedule.installed_of_image image _)
  · exact ⟨by decide,by decide,fun _ lo hi =>
      ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩
  have := rootAddr.bounds u
  unfold Inside FsRun.Records
  exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩

end ParkOutside

end Kernel.Proofs.Direct.RunGuardCold
