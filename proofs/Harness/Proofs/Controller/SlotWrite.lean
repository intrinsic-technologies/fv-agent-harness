import Harness.Proofs.Controller.SlotCopy
import Harness.Proofs.Controller.WriteTrace

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

variable {ed : Edition} {data : Bytes} {vs : List Word}

theorem writes (f : Controller.Text img ed) (ready : AtSend img s vs data)
    (sp : Window.Span live headerAddr.toNat 5)
    (body : Window.Span live requestAddr.toNat data.length) (rs : List Signal) :
    ∃ t x d raw z, WriteTrace s data rs t x d raw z := by
  obtain ⟨t,head,h⟩ := offerHeader f ready.point ready.high ready.addr ready.head
  have call := h.invocation
  obtain ⟨z,e⟩ := session (call.checked rs).plain call.caller sp (by intro h; contradiction)
  by_cases ok : z.returned = true ∧ gpr z.state 0 = 0
  · obtain ⟨u,w,b,tail,_,next⟩ := nextWrite f ready.high ready.buf ready.count h e
      ((zeroIff (call.admits e)).mp ok)
    obtain ⟨m,more⟩ := session (next.invocation.checked z.unused).plain
      next.invocation.caller (by rw [List.length_nil,Nat.zero_add]; exact body)
      (by intro h; contradiction)
    exact ⟨_,_,_,_,_,.body (h.path (by decide)) e ok
      ((next.path (by decide)).prepend tail.route) more⟩
  · exact ⟨_,_,_,_,_,.header (h.path (by decide)) e ok⟩

end JobChannel.Controller.Slot2
