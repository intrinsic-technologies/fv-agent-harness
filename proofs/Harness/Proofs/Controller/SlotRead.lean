import Harness.Proofs.Controller.ReadSpan
import Harness.Proofs.Controller.ReadResult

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

variable {ed : Edition} {r : ReplyHead} {s₀ : Cpu a pages} {data : Bytes}

theorem reads (f : Controller.Text img ed) (file : inputMain.found img)
    (start : Listening img s₀ d) (len : r.accept → data.length = r.size)
    (rs : List Signal) :
    ∃ t x raw z u, ReadTrace s₀ r data rs t x raw z u := by
  obtain ⟨q,p,h⟩ := readHeader f start.point r.bytes r.length
  obtain ⟨m,e⟩ := readCopy h.invocation (h.same.trans start.sp) (by decide)
    (by rw [r.length]; decide) rs
  obtain ⟨w,exit,result⟩ := start.headerStep f file h e len
  by_cases atBody : w.RIP = pcAt 0xb00
  · rw [result.bodyIff.mp atBody] at result
    have body : BodyCall img s₀ w data := result.2
    obtain ⟨_,_,point,_,pull⟩ := body.valid
    obtain ⟨z,run⟩ := readCopy pull.call (pull.sp.trans point.sp) (by decide)
      (Nat.le_trans (Nat.add_le_add_left body.fits.2 _) (by decide)) m.unused
    obtain ⟨u,done,_⟩ := body.step start file run
    exact ⟨_,_,_,_,_,.body (h.path (by decide)) e exit atBody run done⟩
  · exact ⟨_,_,_,_,_,.header (h.path (by decide)) e exit atBody⟩

def Receives (img : ByteArray) (s : Cpu a pages) (d : Bytes) : Prop :=
  ∀ (r : ReplyHead) (data : Bytes), (r.accept → data.length = r.size) →
    ∀ rs, (∃ t x raw z u, ReadTrace s r data rs t x raw z u) ∧
      ∀ t x raw z u, ReadTrace s r data rs t x raw z u →
        ReadResult img s t d data x raw z u (r.plan data (rs.map Signal.outcome))

end JobChannel.Controller.Slot2
