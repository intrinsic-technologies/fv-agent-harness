import Kernel.Proofs.ConsoleRunFromEntry
import Kernel.Proofs.EntryRestoreAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep Kernel.Proofs.Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a z b c : PlatformState} {s i j : Nat} {up : Bool} {x : View}

theorem fromCall (hb : Booted pin w e b₀)
    (arr : LoaderBoundary.Arrival w e a (fun y =>
      RoleLoader.Handoff x y ∧ ServiceInput y.ram ∧
        Wipe.page.backed y.ram ∧ Wipe.boot.backed y.ram) z)
    (start : traceWith e sig b₀ s = z) (cov : CoveredPrefix e sig b₀ s)
    (online : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) s up)
    (hist : MacLog.At w e sig b₀ s) (hm : restricted w z.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b₀) (516+installCost) s z
      (fun j c => ∃ i b, AtScrub w e sig b₀ s z i b up j c ∧
        ServiceInput c.cpu.external ∧ c.cpu.GPR[5] = x.regs[5]) := by
  apply (Handoff.enterTicks (sig := sig) (k := s) hb arr).bind (m := installCost)
  rintro i b ⟨entry,head,service,bp⟩
  apply (fromEntry hb.2.1 arr.1.1.toHigh start cov online hist hm entry head).weaken
  intro j c h
  exact ⟨i,b,h,h.done.service service,(h.done.keep 5 (by decide) (by decide)).trans bp⟩

end Kernel.Proofs.Direct.Console.Payload
