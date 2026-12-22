import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunHexDirection
import Kernel.Proofs.ConsoleRunGuardPC
import Kernel.Proofs.ConsoleRunStatusPC
import Kernel.Proofs.ConsoleRunReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace LoaderBoundary.Direction
boundary_direction Console.Report.render
end LoaderBoundary.Direction

namespace Console
console_schedule Report.run

namespace Report
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b : PlatformState} {i : Nat} {up : Bool}

theorem runFramed (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (pc : (view b).pc = 0x20a130) (sp : (view b).regs[4] = 0x123fe88)
    (ret : memLoad b.cpu.external 0x123fe88 64 = 0x208f12)
    (status : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i up)
    (bound : (ramReadU16 b.cpu.external KernelLinkMap.pinned.adminCountAddr).toNat ≤ 11)
    (hist : MacLog.At w e sig b₀ i) (empty : Writes (obsWith e sig b₀) i = []) :
    Resume.Plan e sig (PC.protect (Check Kernel.Proofs.selectedDestination w e sig b₀)) i b
      (fun j c => Complete w e sig b₀ up i b j c ∧ EntryRestore.Handoff.StringStep b c) :=
  Framed.strings (Framed.Report.run he pos pc sp ret status bound hist empty)

end Report
end Console
end Kernel.Proofs.Direct
