import Kernel.Proofs.ProcessOutScheduleInstallEffect
import Kernel.Proofs.ProcessSwitchTrapInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (Avoids)
open SlotModel.FaultDispatch (InstallTick RestoreTick)
open RunGuardCold (ParkSwitchTick)
set_option autoImplicit false
set_option maxRecDepth 8192

def TrapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => InstallTick w e sig k x y o ∧ Effect e sig k x y o

def TrapStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (v : Fin 16) : Check :=
  fun k x y o => TrapTick w e sig k x y o ∨ ParkSwitchTick w e sig (some v) k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a c : PlatformState} {o : StepObs} {v : Fin 16}

theorem trapNormal (_ : SlotModel.SysTransition.NoRowChange a c)
    (_ : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (fr : Frame High a.cpu.external c.cpu.external)
    (_ : (∃ w, SlotModel.Trap.Interruption w e sig k a c o) ∨
      Avoids High (storesAt e (raiseSignal (sig k) a))) : Effect e sig k a c o := fr

theorem trapPause (hw : valid w) (s : SlotModel.Trap.Interruption w e sig k a c o)
    (_ : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) : Effect e sig k a c o :=
  s.stable.mono fun _ hp => Inputs.stable hw (highInput hp)

theorem TrapStep.restore (h : TrapStep w e sig v k a c o) : RestoreTick w e sig v k a c o := by
  rcases h with t | s
  · exact .inl t.1
  exact .inr s.root

theorem TrapStep.priv (h : TrapStep w e sig v k a c o) : c.cpu.CPL = 0 := by
  rcases h with ⟨t,_⟩ | s
  · rcases t.1.1 with ⟨d,_⟩ | ⟨q,_⟩
    · exact d.priv.2
    exact q.priv.2
  exact s.root.1.1.1.priv.2

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install

set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

copy_replay Kernel.Proofs.ProcessOutScheduleTrap [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveBytes => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.High,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveBytes.input => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.highInput,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallEffect => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.Effect,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallEffect.normal => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.trapNormal,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallEffect.pause => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.trapPause,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallEffect.clean => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.clean,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallTick => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.TrapTick,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallStep => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.TrapStep,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallCert => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.Cert,
  Kernel.Proofs.Direct.RunGuardCold.parkNarrow => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.scan,
  Kernel.Proofs.Direct.RunGuardCold.parkOwnerCall => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.ownerCall
] in Kernel.Proofs.Direct.SlotModel.FaultDispatch.installPausesAt
