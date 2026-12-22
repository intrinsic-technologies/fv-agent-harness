import Kernel.Proofs.ColdGuardPagingNicBarPC
import Kernel.Proofs.NicAdminResetPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Service Kernel.Proofs.Registry
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i k : Nat} {b a : PlatformState}

theorem init_resetPC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (dev : b.nic.dev = {}) (ip : b.cpu.RIP = 0x208d7d) (base : (view b).reg 14 = 0xa8000040) :
    Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) 3 i b
      (ResetPost w e sig .resetting 0x208d95 i b) :=
  NicBar.protectCost (init_reset he h dev ip base) h.cpu.free
    (fun eq => NicBar.ip208d7d.notExec (ip.symm.trans eq))

theorem init_releasePC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (dev : b.nic.dev = { resetting := true })
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (ip : b.cpu.RIP = 0x208dac) (base : (view b).reg 14 = 0xa8000040) :
    Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) 1 i b
      (ResetPost w e sig .released 0x208db4 i b) :=
  NicBar.protectCost (init_release he h dev ptr ip base) h.cpu.free
    (fun eq => NicBar.ip208dac.notExec (ip.symm.trans eq))

end Kernel.Proofs.Direct.NicAdmin
