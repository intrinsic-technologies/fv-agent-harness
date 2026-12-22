import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SlotCPU pcAt)
open Kernel.Spec.Machine (stackPtr)
open scoped JobChannel.Startup.Virtual

theorem resumeInside {outer start finish : SlotCPU} (args : bioArguments outer start)
    (here : start.RIP = pcAt ServiceSite.sendBlock ∨ start.RIP = pcAt ServiceSite.receiveBlock)
    (ret : mbedReturn start finish) : mbedCode finish.RIP ∧ ¬ mbedReturn outer finish := by
  obtain ⟨_,_,target,_,_,hi,_⟩ := args here
  refine ⟨by rw [ret.1]; exact target,?_⟩
  intro out
  have eq : stackPtr start = stackPtr outer :=
    (BitVec.add_left_inj _).mp (ret.2.symm.trans out.2)
  rw [eq] at hi
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
