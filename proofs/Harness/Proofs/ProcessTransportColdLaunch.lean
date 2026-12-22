import Harness.Proofs.ProcessTransportColdThrough

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k : Nat} {s : Slot.CPU}

theorem ColdTrace.boot (cold : ColdTrace) (page : HighMain.BootPage)
    (guest : Slot.ProcessLaunch.ServiceGuest r k s) :
    ∃ root, HighMain.TokenPlan r k s HighMain.PageSegment (HighMain.LaunchComplete r k root) := by
  obtain ⟨root,main,head,first⟩ := ColdTrace.beforePage cold guest
  exact ⟨root,(page main).prepend head first⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
