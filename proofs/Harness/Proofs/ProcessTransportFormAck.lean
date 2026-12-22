import Harness.Proofs.ProcessTransportFormAckPath
import Harness.Proofs.ProcessTransportFormAckControl
import Harness.Proofs.ProcessTransportFormAckMemory
import Harness.Proofs.ProcessTransportFormAckRead
import Harness.Proofs.ProcessTransportFormAckRegs
import Harness.Proofs.ProcessTransportFormAckRet
import Harness.Proofs.ProcessTransportFormAckStack
import Harness.Proofs.HelperSites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport

structure AckSteps : Prop where
  loads : LoadForms
  move : RegMove.Transport
  alu : RegAluSteps
  jump : JccRel8Step
  stack : StackStep
  call : CallRelStep
  update : WriteAluStep
  stores : StoreSteps
  mov : MovStoreStep
  cmp : ReadAlu.CmpM32R32
  add : ReadAlu.AddR64M64
  ret : RetStep

variable {r : KernelRun} {k t i : Nat}

theorem ackBody (steps : AckSteps) (p : Horizon r k t) : AckSites r t :=
  ⟨ackEF7 steps.loads p, ackEFD steps.move p, ackEFF steps.alu p, ackF01 steps.jump p,
   ackF03 steps.loads p, ackF09 steps.alu p, ackF0B steps.alu p, ackF0D steps.jump p,
   ackF0F steps.stack p, ackF10 p, ackF13 steps.stack p, ackF15 steps.stack p,
   ackF16 steps.move p, ackF18 steps.move p, ackF1B steps.move p, ackF22 steps.move p,
   ackF26 p, ackF2D steps.alu p, ackF30 steps.call p, ackF35 steps.update p,
   ackF3C steps.stores p, ackF42 steps.stores p, ackF4C steps.stores p, ackF57 steps.cmp p,
   ackF5D steps.jump p, ackF5F steps.call p, ackF64 steps.add p, ackF6B steps.mov p,
   ackF72 steps.stack p, ackF73 steps.stack p, ackF75 steps.stack p, ackF76 steps.ret p⟩

theorem ackSites (steps : AckSteps) (helpers : AckHelpers)
    (p : Horizon r k t) (view : ViewAt r k t) :
    ∀ i, AckSite i → 0 < siteLength i → ExecutesSite r t i :=
  ackSitesOfBlocks (ackBody steps p) (helpers p view)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
