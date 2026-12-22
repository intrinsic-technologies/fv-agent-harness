import Kernel.Proofs.ProcessSetupExitSpec
import Kernel.Proofs.VisitRandomCallAnswer
import Kernel.Proofs.FsRunReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup.Exit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Pick)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

def Nonblocking (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  RunGuardCold.Fresh.Replied w e sig b j i ip t c ∧
    (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
    Frame FsRun.TableBytes (traceWith e sig b j).cpu.external c.cpu.external

end Kernel.Proofs.Direct.ProcessSetup.Exit
