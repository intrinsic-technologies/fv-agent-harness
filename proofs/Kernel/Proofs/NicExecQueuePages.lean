import Kernel.Proofs.NicExecQueueTicks
import Kernel.Proofs.DmaRunPoll

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j t h : Nat} {r regs : Regs}
  {cmd : ByteArray} {ret base : Addr}

theorem acqFrame (ctrl : NicBar.ControlRun 0 false e sig i x j y) :
    Frame DmaRun.AcqArea x.cpu.external y.cpu.external := by
  apply ctrl.mem.mono
  intro p hp
  right
  change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800 at hp
  unfold Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem RssEntered.pages (out : RssEntered w e sig b t regs r i x j y) :
    DmaRun.BootIdle y.nic.dev ∧ Frame DmaRun.AcqArea x.cpu.external y.cpu.external ∧
    Frame RunService.CqPage x.cpu.external y.cpu.external :=
  ⟨out.current.events.idle,acqFrame out.control,out.caller.cq⟩

end Kernel.Proofs.Direct.NicExec.Queue
