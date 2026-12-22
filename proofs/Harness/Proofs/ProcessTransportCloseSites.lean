import Harness.Proofs.ProcessTransportCloseSitesRange
import Harness.Proofs.ProcessTransportCloseSitesRegisters
import Harness.Proofs.ProcessTransportCloseSitesBranches
import Harness.Proofs.ProcessTransportCloseSitesStack
import Harness.Proofs.ProcessTransportCloseSitesMemory
import Harness.Proofs.ProcessTransportCloseSitesReturn

set_option autoImplicit false
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

theorem finishCloseSite (call : CallRelStep) : FinishCloseSites := by
  intro r k t i p _ lo hi
  exact CloseCallSites.range ⟨close1873 call p⟩ i lo hi

theorem netCloseSite
    (move : RegMove.Transport)
    (alu : RegAluSteps)
    (logic : RegLogicSteps)
    (branch : JccRel8Step)
    (stack : StackStep)
    (call : CallRelStep)
    (load : LoadForms)
    (cmp : ReadAlu.CmpR32M32)
    (cmp32 : ReadAlu.CmpM32Imm8)
    (cmp64 : ReadAlu.CmpM64Imm8)
    (store : StoreSteps)
    (ret : RetStep) : NetCloseSites := by
  intro r k t i p _ lo hi
  have body : CloseBodySites r t := {
    atba6 := closeba6 load p
    atbac := closebac logic p
    atbaf := closebaf alu p
    atbb2 := closebb2 branch p
    atbb4 := closebb4 stack p
    atbb5 := closebb5 move p
    atbb8 := closebb8 stack p
    atbb9 := closebb9 stack p
    atbba := closebba call p
    atbbf := closebbf move p
    atbc2 := closebc2 alu p
    atbc9 := closebc9 load p
    atbcf := closebcf cmp p
    atbd5 := closebd5 branch p
    atbd7 := closebd7 call p
    atbdc := closebdc alu p
    atbdf := closebdf branch p
    atbe1 := closebe1 call p
    atbe6 := closebe6 logic p
    atbe8 := closebe8 branch p
    atbea := closebea cmp32 p
    atbf1 := closebf1 branch p
    atbf3 := closebf3 cmp64 p
    atbfb := closebfb branch p
    atbfd := closebfd load p
    atc03 := closec03 move p
    atc08 := closec08 logic p
    atc0a := closec0a logic p
    atc0c := closec0c call p
    atc11 := closec11 alu p
    atc15 := closec15 stack p
    atc16 := closec16 stack p
    atc17 := closec17 store p
    atc21 := closec21 ret p
  }
  intro j s u bytes input
  exact body.range i lo hi input

end JobChannel.HTTPS.Agent.ServiceElf.Transport
