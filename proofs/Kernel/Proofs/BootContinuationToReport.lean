import Kernel.Proofs.ColdGuardRngDevice
import Kernel.Proofs.BootContinuationRamfs
import Kernel.Proofs.NicExecPosition

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i j k : Nat} {r s : Regs}

structure BeforeReport (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k i : Nat) (b : PlatformState) : Prop where
  serial : NicExec.Serial w e sig model i b
  session : ColdGuard.Session e sig model k b.cpu.external
  roles : BeforeRoles w model b.cpu.external

theorem BeforeReport.through (pre : BeforeReport w e sig model k i b)
    (path : Span e sig NicExec.BeforeConsole i b j c) (live : Live.Ready w e c)
    (frame : Frame (NicExec.Preserved w) b.cpu.external c.cpu.external) :
    BeforeReport w e sig model k j c :=
  ⟨pre.serial.through path live frame,pre.session.preserved live.cpu.world frame,
    pre.roles.frame live.cpu.world frame⟩

end Kernel.Proofs.Direct.BootPair
