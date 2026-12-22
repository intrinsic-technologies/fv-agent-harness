import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunRender
import Kernel.Proofs.ConsoleRunPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b : PlatformState} {i : Nat} {up : Bool}

theorem run (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (pc : (view b).pc = 0x20a130) (sp : (view b).regs[4] = 0x123fe88)
    (ret : memLoad b.cpu.external 0x123fe88 64 = 0x208f12)
    (status : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i up)
    (bound : (ramReadU16 b.cpu.external KernelLinkMap.pinned.adminCountAddr).toNat ≤ 11)
    (hist : MacLog.At w e sig b₀ i) (empty : Writes (obsWith e sig b₀) i = []) :
    Resume.Plan e sig (Check Kernel.Proofs.selectedDestination w e sig b₀) i b (Complete w e sig b₀ up i b) := by
  obtain ⟨hv,hyper⟩ := Hypervisor.ofValid he
  have cur := startCursor pos pc status rfl bound hyper empty
  have data := Fields.entry pos.atIndex status.published hist
  apply preserveStatus pos status
  apply (beginPlan (dest := Kernel.Proofs.selectedDestination) he pos pc sp ret hyper).plan.bind
  intro j a q
  have now := data.frame (q.frame.mono (fieldsStable pos.ready.cpu.world))
  exact q.transmit he cur (render q.pc q.ax ⟨q.sp,q.bp,q.bx⟩ q.pos.ready.cpu.code now q.buf)

end Kernel.Proofs.Direct.Console.Report
