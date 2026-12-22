import Kernel.Proofs.ProcessExecCommitSweep
import Kernel.Proofs.RunGuardPhysicalReleasePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec.Release
open RunGuardCold.ScanLog (LiveTrapTick followReleaseWith)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel (Ready DataKept)
open SlotModel.Trap (Segments)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a : PlatformState} {P : Addr → Prop} {Q : View → Prop} {x : View}

theorem followTrap (handler : SlotModel.Trap.Handler w e sig) (h : Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (seg : Segments a)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (proof : ProcessRings.Release.Code P Ordinary.OtherSite n x Q) (mt : Direct.Matches x (view a)) :
    Ordinary.Cost e sig (LiveTrapTick P w e sig) n k a (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ SlotModel.Kept a c ∧
        DataKept a c ∧ SlotModel.Trap.Caches a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) :=
  (followReleaseWith (k := k) (A := Before) handler h back seg stable
    (fun _ h => h.1) (by unfold Before; decide) proof mt).map
    fun _ _ _ _ _ hit => ⟨hit.1,hit.2.2⟩

end Kernel.Proofs.Direct.ProcessFiles.Exec.Release

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

copy_replay Kernel.Proofs.ExecCommitSweep [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.followRelease => Kernel.Proofs.Direct.ProcessFiles.Exec.Release.followTrap,
  Kernel.Proofs.Direct.Resume.PlanCost => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.history => Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.history
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace
