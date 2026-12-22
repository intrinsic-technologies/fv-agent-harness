import Kernel.Proofs.BootContinuationSpan
import Kernel.Proofs.UserRunReady
import Kernel.Proofs.UserRunTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {s : GrubBoot.State} {source e : PlatformEnv}
  {start model b c : PlatformState} {sig : SignalSchedule} {i j n : Nat}
  {ip sp : Addr} {on : Bool}

structure FirstEntry (e : PlatformEnv) (sig : SignalSchedule) (model b : PlatformState)
    (ip sp : Addr) (j : Nat) (c : PlatformState) : Prop where
  first : Kernel.Proofs.Checked.FirstUser (traceWith e sig model) j
  user : UserRun.Ready 0 c
  pc : c.cpu.RIP = ip
  rsp : c.cpu.GPR[4] = sp
  rax : c.cpu.GPR[0] = 0
  tables : UserRun.TableFrame b c

theorem Through.firstUser (pre : Through w s source e start model sig j)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig model) j) :
    Kernel.Proofs.Checked.FirstUser (traceWith source sig start) j := by
  have eq (t : Nat) (le : t ≤ j) :
      (traceWith source sig start t).cpu.CPL = (traceWith e sig model t).cpu.CPL :=
    congrArg (·.CPL) (pre.context t le).rel.cpu
  exact ⟨(eq j (Nat.le_refl _)).trans first.1,
    fun l lt hit => first.2 l lt ((eq l (Nat.le_of_lt lt)).symm.trans hit)⟩

end Kernel.Proofs.Direct.BootPair
