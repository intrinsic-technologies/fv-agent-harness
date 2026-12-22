import Harness.Proofs.ProcessWorkWriteReplay
import Harness.Proofs.ProcessToolsGuardSession
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

namespace Harness.Proofs.ProcessWorkWrite
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline
open ToolsShared (CPU)
open ProcessResults (Entry Live Output)
open ProcessTools (GuardSession GuardedBody SafeRequest Sample)
open Kernel.Spec.Guarantees.ProcessView (nr)

variable {r : KernelRun} {k n i j : Nat} {s t : CPU}
  {f : Frame} {a : Tools.Action} {live : Live}

theorem WriteTrap.safe (trap : WriteTrap s) (here : Sample r j 1 s)
    (tool : a.tool = .writeFile) : SafeRequest r j a := by
  have number : nr r.state j = 1 ∨ nr r.state j = 4 ∨
      (nr r.state j = 5 ∧ (r.state j).cpu.GPR[7].toNat = 2) := by
    rw [Kernel.Spec.Guarantees.ProcessView.nr,here.rax]
    rcases trap with write | opened | ⟨close,fd⟩
    · exact .inl (by rw [write]; rfl)
    · exact .inr (.inl (by rw [opened]; rfl))
    · have desc : (r.state j).cpu.GPR[7] = 2 := (here.equal.regs.gpr 7).symm.trans fd
      exact .inr (.inr ⟨by rw [close]; rfl,by rw [desc]; rfl⟩)
  refine ⟨fun _ => by rw [tool]; decide,fun _ => by omega,?_,?_,?_,?_⟩ <;>
    intro h <;> exfalso <;> omega

theorem Travel.guarded (h : GuardSession r k n i f a live) (tool : a.tool = .writeFile) :
    Travel r k n i f a live (fun _ => False) := by
  refine ⟨h.past,h.accepted,fun here => (h.active here).toSample,
    fun here path => .inr (h.route here path),?_⟩
  intro es j s pc now req trap _
  obtain ⟨e,t,le,here,ret,after⟩ := h.resume now req
    (fun _ _ _ visit _ => trap.safe (h.active visit).toSample tool)
  have lt := ret.next.order
  have hi := ret.hi
  exact .inr ⟨e.issue,le,by omega,here,ret.call,.inr ⟨e.resume,t,ret,after⟩⟩

end Harness.Proofs.ProcessWorkWrite
