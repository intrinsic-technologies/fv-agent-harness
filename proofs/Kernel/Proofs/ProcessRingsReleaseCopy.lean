import Kernel.Proofs.ProcessRingsReleaseTrap
import Kernel.Proofs.UserCopyNoPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open SlotModel
open ProcessRings.Release (Code)
open RunGuardCold.ScanLog (LiveTrapTick followReleaseWith)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem followReleasePlain {i n : Nat} {b : PlatformState} {P : Addr → Prop}
    {x : View} {Q : View → Prop} (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : Code P OtherSite n x Q)
    (mt : Direct.Matches x (view b)) :
    NoPlan e sig (ProcessRings.Release.Step P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) :=
  (ProcessRings.Release.followWith (A := Away) inp handler (fun _ a => a.1)
    (by unfold Away; decide) h seg proof mt).map fun _ _ _ _ _ s => ⟨s.1,s.2.noEntry⟩

theorem followReleaseTrap {i n : Nat} {b : PlatformState} {P : Addr → Prop}
    {Q : View → Prop} {x : View} (handler : Trap.Handler w e sig) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : Code P OtherSite n x Q) (mt : Direct.Matches x (view b)) :
    NoPlan e sig (LiveTrapTick P w e sig) n i b (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ SlotModel.Kept b c ∧
        DataKept b c ∧ Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) :=
  (followReleaseWith (A := Away) handler h back seg stable (fun _ a => a.1)
    (by unfold Away; decide) proof mt).map fun _ _ _ _ _ s => ⟨s.1,s.2.noEntry⟩

end Kernel.Proofs.Direct.CopyGuard
