import Harness.Proofs.Controller.PassageReply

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

theorem entireCommand (io : AvailableIO r₀ requests commands net results)
    (atRow : At img p 0x2c0 driveSP) (f : Program img ed) (old : Saved p w)
    (q : Index p n turn idx) (h : Entry p idx pos seen (.call call)) :
    ∃ t r, Reaches p r₀ t r ∧
      AvailableIO r requests (commands ++ call.frame.bytes) net results ∧
      ReadStart img p t n turn idx := by
  obtain ⟨r,c',trace,post,run⟩ := toolRun atRow f q h io.command
  have issued := toolPipe atRow f old q h trace io.ready
  rw [wholeSend] at issued
  obtain ⟨t,travel,start⟩ := issued.control.2
  exact ⟨_,_,(run r₀ rfl).after travel,⟨io.request,post,issued.queue,io.reply,io.result⟩,start⟩

theorem inboundResult (io : AvailableIO r₀ requests commands net (data ++ rest))
    (offer : Offer img p q w i j .result x data)
    (range : resultAddr.toNat ≤ x.toNat ∧ x.toNat + data.length ≤ headerEnd) :
    ∃ t r, Reaches p r₀ t r ∧ AvailableIO r requests commands net rest ∧
      Resumed img q t j 0 ∧ Resident t.external x data := by
  have inv := offer.inv
  obtain ⟨z,c,e,pull,ret,bytes,left⟩ := fullRead .result inv offer.atCall.depth
    (Nat.le_trans (by decide) range.1) (Nat.le_trans range.2 (by decide)) io.result
  have step := Reaches.cycle (q := r₀) (q' := {r₀ with result := c})
    (rs := Outbox.blocksFor data) (t := z.state) inv.enter.rip (.result inv.args.fd pull)
  exact ⟨_,_,step.prepend offer.route,⟨io.request,io.command,io.ready,io.reply,left⟩,
    offer.resume e ret (fun _ => range),bytes⟩

end JobChannel.Controller.Slot2
