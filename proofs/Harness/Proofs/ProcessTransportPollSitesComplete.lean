import Harness.Proofs.ProcessTransportPollSitesDispatch
import Harness.Proofs.ProcessTransportPollSitesRegisters
import Harness.Proofs.ProcessTransportPollSitesBranches
import Harness.Proofs.ProcessTransportPollSitesMemory
import Harness.Proofs.ProcessTransportPollSitesReturn
import Harness.Proofs.ProcessSlotStoreMov

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open PollSites

theorem pollForms
    (stackOp : StackStep)
    (callOp : CallRelStep) (retOp : RetStep)
    (moveOp : RegMove.Transport) (arith : RegAluSteps)
    (logic : RegLogicSteps) (branch : JumpTransport)
    (condOp : CondStep) (extendOp : ExtendTransport)
    (loadOp : LoadForms) (storeOp : StoreSteps)
    (readOp : ReadAlu.Transport) (writeOp : WriteAluStep) : PollForms := by
  apply PollSites.forms
  intro r k t p _
  exact {
    block75d := ⟨at75d stackOp p, at75e p, at761 stackOp p,
      at763 stackOp p, at765 stackOp p, at767 stackOp p,
      at769 stackOp p, at76a arith p, at76e callOp p,
      at773 logic p, at775 branch p, at77b logic p,
      at77e moveOp p, at785 moveOp p, at78a moveOp p,
      at78f p, at792 callOp p, at797 arith p,
      at79b branch p, at7a1 logic p, at7a4 branch p,
      at7aa branch p, at7b0 writeOp p, at7b7 arith p,
      at7bb branch p, at7c1 extendOp p, at7c8 logic p,
      at7cc moveOp p, at7cf arith p, at7d5 branch p,
      at7db extendOp p, at7e2 moveOp p⟩
    block7e4 := ⟨at7e4 logic p, at7e7 arith p, at7ea branch p,
      at7f0 readOp p, at7f7 branch p, at7fd loadOp p,
      at803 logic p, at805 readOp p, at80b branch p,
      at811 loadOp p, at817 logic p, at819 readOp p,
      at81f branch p, at825 logic p, at828 logic p,
      at82b arith p, at82e branch p, at834 extendOp p,
      at83b logic p, at83f moveOp p, at843 moveOp p,
      at848 arith p, at84b branch p, at851 moveOp p,
      at855 arith p, at858 branch p, at85e extendOp p,
      at863 logic p, at867 readOp p, at86e branch p,
      at874 moveOp p, at878 arith p⟩
    block87c := ⟨at87c extendOp p, at880 logic p, at884 readOp p,
      at88b branch p, at891 extendOp p, at897 logic p,
      at89b logic p, at89f arith p, at8a3 branch p,
      at8a9 arith p, at8ac p, at8af arith p,
      at8b2 branch p, at8b8 extendOp p, at8bc logic p,
      at8bf branch p, at8c5 loadOp p, at8c9 loadOp p,
      at8cc logic p, at8cf logic p, at8d1 readOp p,
      at8d8 branch p, at8de logic p, at8e0 logic p,
      at8e3 branch p, at8e9 loadOp p, at8ef arith p,
      at8f1 arith p, at8f3 branch p, at8f9 arith p,
      at8fd branch p, at8ff moveOp p⟩
    block904 := ⟨at904 extendOp p, at908 arith p, at90b branch p,
      at90d arith p, at910 branch p, at912 logic p,
      at914 branch p, at916 loadOp p, at91a branch p,
      at91c loadOp p, at920 arith p, at923 branch p,
      at925 extendOp p, at92a logic p, at92e storeOp p,
      at935 moveOp p, at937 branch p, at939 arith p,
      at93c branch p, at93e moveOp p, at941 moveOp p,
      at945 arith p, at949 arith p, at94c arith p,
      at94f branch p, at951 extendOp p, at958 logic p,
      at95b branch p, at961 moveOp p, at964 arith p,
      at969 branch p, at96b storeOp p⟩
    block974 := ⟨at974 arith p, at977 storeOp p, at97e storeOp p,
      at984 extendOp p, at988 logic p, at98c storeOp p,
      at992 moveOp p, at995 storeOp p, at99b storeOp p,
      at9a5 branch p, at9aa writeOp p, at9b1 arith p,
      at9b4 arith p, at9b8 branch p, at9be branch p,
      at9c3 logic p, at9c6 branch p, at9c8 extendOp p,
      at9cc logic p, at9d0 moveOp p, at9d3 storeOp p,
      at9d9 movStoreStep p, at9dd storeOp p, at9e1 storeOp p⟩
    block9e9 := ⟨at9e9 loadOp p, at9ec loadOp p, at9f0 p,
      at9f4 arith p, at9f7 branch p, at9f9 logic p,
      at9fc branch p⟩
    block9fe := ⟨at9fe readOp p, ata05 branch p, ata0b p,
      ata12 moveOp p, ata17 arith p, ata1a arith p,
      ata1d condOp p, ata21 logic p, ata24 moveOp p,
      ata2b branch p, ata2d arith p, ata30 p,
      ata37 arith p, ata3a logic p, ata3c loadOp p,
      ata40 moveOp p, ata44 moveOp p, ata48 storeOp p,
      ata4c arith p, ata4f arith p, ata52 branch p,
      ata54 arith p, ata57 movStoreStep p, ata5e arith p,
      ata61 storeOp p, ata68 writeOp p, ata6f readOp p,
      ata73 branch p, ata75 readOp p, ata7c branch p,
      ata7e arith p, ata81 storeOp p⟩
    blocka88 := ⟨ata88 storeOp p, ata92 branch p, ata94 writeOp p,
      ata9b loadOp p, ataa1 moveOp p, ataa6 logic p,
      ataa8 logic p, ataaa callOp p, ataaf logic p,
      atab1 branch p, atab7 branch p, atab9 loadOp p,
      atabf readOp p, atac5 branch p, atacb callOp p,
      atad0 readOp p, atad7 branch p, atadd loadOp p,
      atae3 moveOp p, atae6 storeOp p, ataec arith p,
      ataef branch p, ataf1 moveOp p, ataf8 branch p,
      atafa moveOp p, atb01 branch p, atb03 moveOp p,
      atb0a movStoreStep p, atb11 storeOp p, atb1b moveOp p,
      atb20 arith p, atb24 stackOp p⟩
    blockb25 := ⟨atb25 stackOp p, atb27 stackOp p, atb29 stackOp p,
      atb2b stackOp p, atb2d stackOp p, atb2e retOp p,
      atb2f writeOp p, atb36 loadOp p, atb3c storeOp p,
      atb42 p, atb49 arith p, atb4c moveOp p,
      atb51 arith p, atb54 condOp p, atb58 movStoreStep p,
      atb5f callOp p, atb64 readOp p, atb6b movStoreStep p,
      atb72 callOp p, atb77 logic p, atb79 branch p,
      atb7b arith p, atb7f stackOp p, atb80 stackOp p,
      atb82 stackOp p, atb84 stackOp p, atb86 stackOp p,
      atb88 stackOp p, atb89 branch p, atb8e moveOp p,
      atb95 branch p, atb9a moveOp p, atba1 branch p⟩
  }

theorem pollAvailableForms
    (stackOp : StackStep) (callOp : CallRelStep)
    (retOp : RetStep) (moveOp : RegMove.Transport)
    (logic : RegLogicSteps) (condOp : CondStep)
    (readOp : ReadAlu.Transport) :
    ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
      SiteRange r t 0x12aa 0x12d6 := by
  intro r k t p _
  refine SiteRange.join (SiteRange.one (b := 0x12ab) (at12aa stackOp p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12ae) (at12ab p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12b3) (at12ae callOp p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12b6) (at12b3 logic p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12b9) (at12b6 condOp p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12c0) (at12b9 readOp p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12c3) (at12c0 condOp p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12ca) (at12c3 readOp p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12cd) (at12ca condOp p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12cf) (at12cd logic p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12d1) (at12cf logic p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12d4) (at12d1 moveOp p) (by decide +kernel)) ?_
  refine SiteRange.join (SiteRange.one (b := 0x12d5) (at12d4 stackOp p) (by decide +kernel)) ?_
  exact SiteRange.one (b := 0x12d6) (at12d5 retOp p) (by decide +kernel)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
