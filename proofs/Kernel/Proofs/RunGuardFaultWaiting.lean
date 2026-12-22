import Kernel.Proofs.RunGuardAnswerPending
import Kernel.Proofs.NetRunPendingDenialFault
import Kernel.Proofs.AssemblyDenialHistory
import Kernel.Proofs.UserFaultCheckedSwitchRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (roundSlot retrySp switchRetry RetryOutside stateWord IdleOutside
  OutsideScan IdlePoll ScanWords scanTop)
open SlotModel.FaultDispatch (RetryApproach retryStackInputs idle_scan exitSurvivorFrame ExitStack)
open SlotModel.FaultDispatch.PrepCleanup (RootRich richSwitch)
open SlotModel.NetRun.Denial (survivor_state)
open NetRun.DenialVisit (Waiting)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f g d c : PlatformState} {i v : Fin 16} {ret : Addr}
  {k l m q first n : Nat} {u : Option (Fin 16)} {idle flag : Bool}

theorem TrapFailure.waitingReaped (h : TrapFailure w e sig b x i ret l f m g)
    (s : TrapReaped w e sig i m g q d) (ne : v ≠ i) (old : Waiting f v) :
    Waiting d v := by
  have roles : Frame ProcessRun.RoleBytes f.cpu.external g.cpu.external :=
    h.exit.guards.mono fun _ hp => .inr hp
  have same : stateWord g.cpu.external v = stateWord f.cpu.external v :=
    roles.load (n := 32) (ProcessRun.role_inside v (off := 688) (by decide) (by decide))
  have live := (SlotModel.ProcessRun.Orphan.frame_live (c := g) (.refl _) v).mpr
    (.inl (same.trans old.1))
  obtain ⟨_,_,_,u,sweep,_,_,mem,_,_,pop⟩ := s.history
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have fr := exitSurvivorFrame (u := u) (f := d) stack sweep.out mem pop ne live
  exact ⟨(survivor_state fr).trans (same.trans old.1),h.pending s v ne old.1 old.2⟩

end Kernel.Proofs.Direct.RunGuardCold
