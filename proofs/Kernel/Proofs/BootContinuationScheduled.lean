import Kernel.Proofs.BootContinuationConsole
import Kernel.Proofs.BootContinuationDma
import Kernel.Proofs.BootContinuationPrefix
import Kernel.Proofs.ConsoleRunSetup
import Kernel.Proofs.FlowCertScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c model : PlatformState} {o : StepObs}

theorem FlowCert.Tracked.modelReplay (tracked : FlowCert.Tracked w e sig k b c o) :
    BootPair.ModelReplay w e sig k b := by
  cases tracked.evidence with
  | ordinary ready back _ cert matchView =>
    exact BootPair.ModelReplay.dmaCursor ready.cpu ready.context back cert matchView
  | enter trip => exact (BootPair.ModelReplay.liveInterrupt trip).1
  | leave trip => exact (BootPair.ModelReplay.liveInterrupt trip).2

namespace Console
variable {dest : Destination} {op : Op} {t : BusCpu}

theorem Pause.modelReplay (pause : Pause w e sig k b c o) :
    BootPair.ModelReplay w e sig k b := by
  cases pause with
  | enter _ trip => exact (BootPair.ModelReplay.liveInterrupt trip).1
  | leave _ trip => exact (BootPair.ModelReplay.liveInterrupt trip).2

theorem Issued.clearNmi (h : Issued op e b t) (pre : CpuBoundary w e b) :
    ¬ Resume.Pending b := by
  letI : Bindings := bindAt e b
  intro pending
  have nmi : (input e b).Current_Event = .NMI_Event := pending
  rcases h.cpu.armed.ready.event.2.2.2.2 with none | ⟨irq,_⟩ | ⟨_,blocked⟩
  · cases nmi.symm.trans none
  · cases nmi.symm.trans irq
  · have free : (input e b).Event_Blocked.NMI_BLOCKED = false := pre.free
    cases free.symm.trans blocked

theorem Serviced.modelReplay (svc : Serviced op w e (raiseSignal (sig k) b) c o)
    (pre : Live.Ready w e b) : BootPair.ModelReplay w e sig k b := by
  obtain ⟨t,issue,_,_⟩ := svc.issued
  have ready := (pre.raise (sig k)).cpu
  intro s source start model J x h
  refine BootPair.ModelReplay.uart ready (issue.clearNmi ready) issue.map ?_ h
  have site := issue.site
  cases op with
  | setup a v => exact .inl ⟨site.2,.inl ⟨a,v,site.1⟩⟩
  | send => exact .inl ⟨site.2,.inr site.1⟩
  | poll => exact .inr ⟨site.1,site.2⟩

theorem Access.modelReplay (h : Access dest w e sig model k b c o) :
    BootPair.ModelReplay w e sig k b := by
  rcases h with pause | ⟨ready,⟨_,svc⟩,_⟩
  · exact pause.modelReplay
  · exact svc.modelReplay ready

end Console

end Kernel.Proofs.Direct
