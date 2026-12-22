import Kernel.Proofs.NicAdminMacRestStep
import Kernel.Proofs.NicAdminMacSchedule
import Kernel.Proofs.HighCopyIngressAfterCleanup
import Kernel.Proofs.FlowCertAssemblyRestCases
import Kernel.Proofs.FamilyVmAnswer
import Kernel.Proofs.RoleLoaderSysArchTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (PidStep)
open SlotModel.UserAlloc.Vm (VmLog EntryStep)
open RunGuardCold.SysArch (ArchStep)
open Schedule (BaseStep)
open RunIngress (PairedAll PairedAny ReloadSource)
open Assembly.Slice (CheckedTick CheckedRest)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b m x y : PlatformState} {k : Nat} {o : StepObs}

theorem quietPid (s : PidStep w e sig k x y o) :
    RunMac.BeforeStore e (raiseSignal (sig k) x) ∧ o.mmioWrites = [] :=
  ⟨s.beforeStore,(RunService.QuietCpu.dispatch s.dispatch).empty⟩

theorem checkedPid (s : PidStep w e sig k x y o) : CheckedRest w e sig b k x y o :=
  ⟨⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩,.inl (quietPid s)⟩

theorem pairedPid (s : PidStep w e sig k x y o) : PairedAll w e sig b k x y o :=
  Or.inl (PairedAny.pid s)

theorem quietVm (h : VmLog w e sig m k x y o) :
    RunMac.BeforeStore e (raiseSignal (sig k) x) ∧ o.mmioWrites = [] := by
  have safe := h.safe
  rcases h.step.1 with kernel | trap | wr
  · exact ordinary kernel safe
  · refine ⟨?_,trap.live.quiet.2.2⟩
    rcases trap with irq | ⟨_,r⟩
    · exact irq.beforeStore
    · obtain ⟨_,issue,_⟩ := r.bus
      rw [issue.log] at safe
      exact SlotModel.Trap.Issued.beforeStore issue safe
  · exact ⟨noStores wr.replays wr.log,wr.live.quiet.2.2⟩

theorem checkedVm (h : VmLog w e sig b k x y o) : CheckedRest w e sig b k x y o :=
  ⟨h.step.2,.inl (quietVm h)⟩

theorem pairedVm (h : VmLog w e sig m k x y o) : PairedAll w e sig b k x y o := by
  rcases h.step.1 with kernel | trap | wr
  · exact Or.inl (PairedAny.kernel kernel)
  · exact Or.inl (Or.inl (Or.inr (Or.inl trap)))
  · exact Or.inr (Or.inl (ReloadSource.ofWrite wr))

theorem quietBase (q : Registry.PC.protect (BaseStep w e sig) k x y o) :
    RunMac.BeforeStore e (raiseSignal (sig k) x) ∧ o.mmioWrites = [] :=
  starting q.1.1.1.toStartCheck q.1.1.2

theorem checkedArch (s : ArchStep w e sig k x y o) (edge : Edge e sig k x y o) :
    CheckedRest w e sig b k x y o :=
  ⟨s.checked edge b,.inl (s.elim quietPid quietBase)⟩

theorem pairedArch (s : ArchStep w e sig k x y o) : PairedAll w e sig b k x y o :=
  s.elim pairedPid fun q => Or.inl (Or.inr (Or.inr (Or.inl q.1.1.1)))

end Kernel.Proofs.Direct.NicAdmin.Mac
