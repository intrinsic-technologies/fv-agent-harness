import Kernel.Proofs.RunServiceRegistration
import Kernel.Proofs.ScheduleRunIretPlan
import Kernel.Proofs.EgressRunDebtCpu
import Kernel.Proofs.RunServiceDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.TrapLanding.Debug (Physical)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k : Nat} {o : StepObs} {i : Fin 16} {f : Addr}

theorem physicalNic (hw : valid w) (s : Physical w e sig k x y o) :
    EgressRun.NicFrame w e sig k x := by
  rcases s with normal | ⟨_,_,entry,_,_⟩
  · rcases normal.step with trap | ⟨_,_,restore⟩
    · exact .trap hw trap
    · refine ⟨_,restore.iret.bus.ram,?_⟩
      change Frame _ x.cpu.external (raiseSignal (sig k) x).cpu.external
      rw [(raised_fields _ _).2.2.2.2.1]
      exact .refl _
  · exact .user entry.retirement

structure GuardedCpu (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop extends QuietCpu e sig k x y o where
  nic : EgressRun.NicFrame w e sig k x
  log : MacLog.Replays e (raiseSignal (sig k) x)
  skip : ∀ u v, (MacLog.flagAddr u,v) ∉ storesAt e (raiseSignal (sig k) x)

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardedCpu.protect (s : GuardedCpu w e sig k x y o) :
    DmaRun.Protected e sig k x y o :=
  s.cpu.protect s.priv s.empty s.log s.skip

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardedCpu.offline (s : GuardedCpu w e sig k x y o) (edge : Edge e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (down : Tx.nicOffline KernelLinkMap.pinned x) :
    Tx.nicOffline KernelLinkMap.pinned y := by
  obtain ⟨t,step,rfl,_⟩ := retired_iff.mp edge
  have cfg : (raiseSignal (sig k) x).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [(raised_fields _ _).1,dma]
  obtain ⟨m,ret,fr⟩ := cpu_frame (D := fun p => ∃ u, p = MacLog.flagAddr u) s.log (by
    rintro _ v mem ⟨u,rfl⟩
    exact s.skip u v mem)
  refine (DmaRun.online_flag cfg e t).trans ?_
  rw [Option.some.inj (step.ram.symm.trans ret)]
  exact (MacLog.flag_frame fun u => fr _ ⟨u,rfl⟩).trans down

theorem GuardedCpu.kernel (hw : valid w) (s : SlotModel.KernelChecked w e sig k x y o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    GuardedCpu w e sig k x y o :=
  ⟨.kernel s,.kernel hw s,s.replays,(RunMac.Skip.ofWindows safe).flag⟩

theorem GuardedCpu.start (hw : valid w) (s : Schedule.StartCheck w e sig k x y o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    GuardedCpu w e sig k x y o := by
  refine ⟨.start s,?_,s.log,(RunMac.Skip.ofWindows safe).flag⟩
  rcases s.launch with ordinary | control
  · exact .kernel hw ordinary
  · exact .empty s.log control.stores

theorem GuardedCpu.save (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (s : Schedule.SaveCheck w e sig i k x y o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    GuardedCpu w e sig k x y o := by
  have log := s.replays env
  refine ⟨.save env s,?_,log,(RunMac.Skip.ofWindows safe).flag⟩
  rcases s with ordinary | ⟨_,_,_,_,save⟩
  · exact .kernel hw ordinary
  · apply cpu_frame log
    rw [save.stores]
    intro p v hit mem
    have bounds := FxState.Save.region_bounds i (FxState.saveJournal_dest _ _ hit)
    exact SlotModel.Workspace.device hw mem (.inl ⟨by omega,bounds.2⟩)

theorem GuardedCpu.change (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (s : Schedule.SaveCheck w e sig i k x y o ∨ Schedule.StartCheck w e sig k x y o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    GuardedCpu w e sig k x y o :=
  s.elim (fun r => .save hw env r safe) fun r => .start hw r safe

theorem GuardedCpu.iret (hw : valid w) (s : Schedule.UserReturn.CheckedReturn w e sig k x y o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    GuardedCpu w e sig k x y o := by
  rcases s with ordinary | ⟨control,log,_⟩
  · exact .kernel hw ordinary safe
  · exact ⟨.control control log,.empty log control.stores,log,(RunMac.Skip.ofWindows safe).flag⟩

theorem GuardedCpu.exit (hw : valid w) (s : SlotModel.ExitStep w e sig i f k x y o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    GuardedCpu w e sig k x y o := by
  have log := s.replays
  refine ⟨.exit s,?_,log,(RunMac.Skip.ofWindows safe).flag⟩
  rcases s with ordinary | ret
  · exact .kernel hw ordinary
  cases ret with
  | pause p => exact EgressRun.NicFrame.kernel (y := y) (o := o) hw (.inl p)
  | sysret _ q => exact .empty log q.bus.stores

end Kernel.Proofs.Direct.RunService
