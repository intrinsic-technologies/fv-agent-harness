import Harness.Proofs.ProcessTransportHighSysProtectedSpec
import Harness.Proofs.ProcessTransportHighSysMove

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem protectedStep (entry : HighMain.ProtectedEnter) (testReturn : HighMain.ProtectedGuard)
    (advance : HighMain.ProtectedCount) : ProtectedStep := by
  exact stepWith ProtectedPath (fun h => h.toCertPath) (fun a b => a.join b)
    entry testReturn advance

theorem protectedMove (issue : HighMain.ProtectedToSyscall)
    (finish : ProtectedStep) : ProtectedMove := by
  intro p s here ready lt
  obtain ⟨a,path,args⟩ := issue here ready lt
  refine ⟨a,path,args,?_⟩
  intro env b bs trap
  exact finish path.toCertPath.forget args ready lt trap

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
