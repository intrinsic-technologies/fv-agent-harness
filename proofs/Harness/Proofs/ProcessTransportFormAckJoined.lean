import Harness.Proofs.ProcessTransportFormAckClosure
import Harness.Proofs.ProcessSlotStoreMov
import Harness.Proofs.HelperSitesProof

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

theorem ackFormsOfRules (loads : LoadForms) (move : RegMove.Transport)
    (alu : RegAluSteps) (jump : JccRel8Step) (stack : StackStep) (call : CallRelStep)
    (update : WriteAluStep) (stores : StoreSteps) (cmp : ReadAlu.CmpM32R32)
    (add : ReadAlu.AddR64M64) (ret : RetStep) (logic : RegLogicSteps)
    (branch : JmpRel8Step) (multiply : ImulLoadImmStep) : AckForms :=
  ackFormsOf ⟨loads,move,alu,jump,stack,call,update,stores,movStoreStep,cmp,add,ret⟩
    (ackHelpersOf stack ret call move alu logic jump branch loads stores multiply add)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
