import Harness.Proofs.ProcessTransportFormHelpersSites

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def AckHelpers : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    ExecutesSite r t 0x9e4 ∧ MoveForwardSites r t ∧ MoveBackSites r t ∧
    NowNsSites r t ∧ ClockSystemSites r t ∧ ClockResumeSites r t

def Syscall2Helpers : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0xee6 0xef3 ∧ SiteRange r t 0xef5 0xef7

end JobChannel.HTTPS.Agent.ServiceElf.Transport
