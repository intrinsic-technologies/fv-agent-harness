import Harness.Proofs.Controller.PassageIO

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

open JobChannel.Broker
open _root_.JobChannel.Harness.Traffic.Atomic
open Dispatch Writing Parsing
variable {p q w y r : Cpu a pages} {k turn idx pos seen : Nat} {ed : Edition}
  {call : Harness.Call} {data sent : Bytes} {rs extra : List Signal}
  {c c' : Harness.Traffic.Channel} {z : Stop (Slot a pages)}
variable {seed : Ram} {net results : Bytes} {last : Ports}
variable {p₀ p₁ p₂ p₃ p₄ : Cpu a pages} {r₀ r₁ r₂ final : Ports} {requests commands : Bytes}
  {cfg : Harness.Config} {stream rest unread : Bytes} {keys : List Bytes}
  {items : List Harness.Item} {history records : List Harness.Record} {frame : Harness.Frame}
  {pipe : Harness.Pipe} {f : Harness.Isolation.Flow} {slot fuel : Nat} {plan : Harness.Plan}
  {work : Harness.Work} {record : Harness.Record}

theorem entireWrite (io : AvailableIO r₀ requests commands net results)
    (go : Controller.Dispatch img p q w i j [] .request x data)
    (space : Storage p) (sp : stackPtr p = driveSP)
    (span : Window.Span pages x.toNat data.length)
    (inside : internal (pcAt i).toNat := by decide) :
    ∃ t r, Reaches p r₀ t r ∧ AvailableIO r (requests ++ data) commands net results ∧
      Resumed img p t j 0 := by
  have inv := go.invocation
  have offer : Offer img p q w i j .request x data :=
    ⟨⟨inv.start.toPlaced,space.move (Scratch.still go.setup.mem).change,
      go.same.trans sp⟩,(CheckedTravel.path go.setup.encoded).join
        (CheckedTravel.step inv.start.rip inv.call.checked inside),.still go.setup.mem,inv⟩
  obtain ⟨z,c,e,flush,post⟩ := writeRing (rs := Outbox.blocksFor data) (extra := [])
    .request inv span io.request (by rw [List.append_nil])
  have agree := inv.admits e
  rw [fullTransfer] at agree
  have done_ : z.returned = true := agree.endState.1
  have used : z.unused = [] := signalEq (extra := []) agree.unused
  have sent : z.sent = data := agree.sent
  rw [done_,used] at flush
  rw [sent] at post
  have ret := offer.resume e agree.endState.2 (by intro bad; contradiction)
  have step := Reaches.cycle (q := r₀) (q' := {r₀ with request := c})
    (rs := Outbox.blocksFor data) (t := z.state) inv.enter.rip (.request inv.args.fd flush)
  exact ⟨_,_,step.prepend offer.route,⟨post,io.command,io.ready,io.reply,io.result⟩,
    ret.point,offer.memory.join ret.scratch,thenKept go.kept ret.kept,
    by rw [ret.offset,go.setup.mem],ret.rc⟩

theorem entireRequest (io : AvailableIO r₀ requests commands net results)
    (start : Sending img ed cfg p₀ p keys turn d) (f : Controller.Text img ed) :
    ∃ t r, Reaches p r₀ t r ∧
      AvailableIO r (requests ++ (Harness.Frame.request (d ++ cfg.last)).bytes) commands net results ∧
      Awaiting img ed cfg p₀ t keys turn d := by
  obtain ⟨_,_,head⟩ := offerHeader f start.ready.point start.ready.high start.ready.addr start.ready.head
  obtain ⟨t,r₁,first,io₁,ret⟩ := entireWrite io head start.space start.depth headerSpan
  obtain ⟨a,go,body⟩ := start.payload f ret
  obtain ⟨_,_,more⟩ := offerBody f (body.point.frame 2) body.buf body.size
  obtain ⟨u,r₂,second,io₂,ok⟩ := entireWrite io₁ more body.point.space body.point.depth
    (bodySpan body.buf.size)
  obtain ⟨y,path,wait⟩ := body.listen f ok
  refine ⟨y,r₂,(((first.after go).join second).after path),?_,wait⟩
  rw [Harness.Frame.bytes,← List.append_assoc]
  exact io₂

end JobChannel.Controller.Slot2
