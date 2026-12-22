import Kernel.Proofs.RunServiceScheduled
import Kernel.Proofs.RunServiceProgrammed
import Kernel.Proofs.RunServiceRelease
import Kernel.Proofs.NicBarRx
import Kernel.Proofs.DmaRunFifo

namespace Kernel.Proofs.Direct.RunService
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false

structure Preparing (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop extends Scheduled e sig b k x where
  enabled : Enabled x.nic.dev
  empty : NicBar.RxEmpty x.nic.dev
  zero : ClearCq x.cpu.external
  programmed : Programmed x.nic.cfg x.nic.dev x.cpu.external
  idle : DmaRun.BootIdle x.nic.dev

end Kernel.Proofs.Direct.RunService
