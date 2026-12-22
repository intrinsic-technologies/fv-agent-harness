import Harness.Proofs.ProcessToolsLaunchGuest
import Kernel.Proofs.ProcessLaunchBoot
import Kernel.Proofs.ProcessLaunchCoreVisit
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessTools
open Kernel.Spec.Guarantees Kernel.Spec.Elf
open Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessLaunch
open Harness.Spec.Runtime

private theorem bootPin (r : KernelRun) : Booted pin r.world r.env r.initial := by
  rw [pin_eq_pinned]
  exact r.boot

theorem toolsAtBoot {r : KernelRun} {k : Nat} (tools : r.world.elfTools = ToolsElf.image)
    (first : FirstUser r.state k) :
    KeptImage (r.state k).cpu.external 1 ToolsElf.image ∧ ToolsImage r k := by
  have kept : KeptImage (r.state k).cpu.external 1 r.world.elfTools :=
    firstImages (sig := r.signals) (bootPin r) first .tools
  rw [tools] at kept
  have svc := ProcessLaunch.firstUser (sig := r.signals) (bootPin r) first
  exact ⟨kept,kept.userWindow (bootPin r) first.covered svc,kept.loaded⟩

theorem toolsLaunch (visits : FreshVisits) : ToolsLaunch := by
  intro r k n tools first cov
  obtain ⟨kept,start⟩ := toolsAtBoot tools first
  refine ⟨start,?_⟩
  intro j hj visit
  have boot := bootPin r
  obtain ⟨fresh,frame⟩ := ProcessLaunch.initial visits boot first cov 1 (by decide) j hj visit
  have entry : elfEntry ToolsElf.image = 0x100000000 := ToolsElf.startup.2.1
  rw [show ProcessView.image r.world 1 = ToolsElf.image from tools,entry] at fresh
  have atVisit := kept.unchanged frame
  have now : ToolsImage r j :=
    ⟨atVisit.userWindow boot (cov.mono hj) visit.1,atVisit.loaded⟩
  exact start.entry now visit (ProcessBoundary.root boot (cov.mono hj) visit.1) frame fresh
    (firstVisitClear visits boot first cov 1 (by decide) j hj visit)

end JobChannel.HTTPS.Agent.ProcessTools
