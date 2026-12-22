import Harness.Spec.Service.HistoryModel
import Harness.Proofs.ServiceHistoryPolicy
import Harness.Spec.Service.HistoryField
import Harness.Proofs.SpecSupport.Service.HistoryUTF8

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace JobChannel.HTTPS.Agent.ServiceElf.History
open _root_.JobChannel.Harness Provider Controller.UTF8

theorem callJson (c : Call) (f : Frame) :
    (Record.call c f).json = callLead c ++ addition (.call c f) := by
  simp only [Record.json,callLead,addition,outputLead,List.append_assoc]
  rfl

variable {input tail before : Bytes}

end JobChannel.HTTPS.Agent.ServiceElf.History
