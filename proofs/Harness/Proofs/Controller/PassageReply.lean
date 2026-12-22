import Harness.Proofs.Controller.PassageRequest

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

theorem inboundReply (io : AvailableIO r₀ requests commands (data ++ rest) results)
    (path : Travel p w) (inv : Invocation img q w i j [] .reply x data)
    (sp : stackPtr q = driveSP) (old : Known q keys)
    (range : replyAddr.toNat ≤ x.toNat ∧ x.toNat + data.length ≤ headerEnd) :
    ∃ z r, Reaches p r₀ z.state r ∧ AvailableIO r requests commands rest results ∧
      Session w .reply x w [] data (Outbox.blocksFor data) z ∧
      CoreTransfer.Returned w z.state 0 ∧ Resident z.state.external x data ∧ Known z.state keys := by
  obtain ⟨z,c,e,pull,ret,bytes,left⟩ := fullRead .reply inv sp
    (Nat.le_trans (by decide) range.1) (Nat.le_trans range.2 (by decide)) io.reply
  have step := Reaches.cycle (q := r₀) (q' := {r₀ with reply := c})
    (rs := Outbox.blocksFor data) (t := z.state) inv.enter.rip (.reply inv.args.fd pull)
  exact ⟨z,_,step.prepend path,⟨io.request,io.command,io.ready,left,io.result⟩,
    e,ret,bytes,replyKeys inv sp range e old⟩

theorem entireReply (io : AvailableIO r₀ requests commands
      ((Harness.Frame.reply data).bytes ++ rest) results)
    (start : Awaiting img ed cfg p₀ p keys turn d) (f : Controller.Text img ed)
    (k : Driver img ed) (fits : JobChannel.fits replyMax data.length) :
    ∃ t r, Reaches p r₀ t r ∧ AvailableIO r requests commands rest results ∧
      ParserEntry img p t d data ∧ Known t keys := by
  let r : ReplyHead := ⟨0x11,data.length,Nat.lt_of_le_of_lt fits.2 (by decide)⟩
  have valid : r.accept := ⟨rfl,fits⟩
  rw [Harness.Frame.bytes,List.append_assoc] at io
  obtain ⟨u,a,hd⟩ := readHeader f start.listening.point r.bytes r.length
  have h := hd.invocation
  have path := (Travel.path hd.setup.route).join (Travel.step h.start.rip h.call.step)
  have old := (Scratch.still hd.setup.mem).known start.context.known
  obtain ⟨m,r₁,first,io₁,run,_,_,known⟩ := inboundReply (data := r.bytes) (rest := data ++ rest)
    io path h (hd.same.trans start.listening.sp) old (by rw [r.length]; decide)
  obtain ⟨b,pb,read,_,len,table⟩ := start.listening.checked k.input hd run
    (by rw [fullTransfer])
  rw [ite_eq_left valid] at pb read
  obtain ⟨v,y,body⟩ := pull k.input f start.listening read len valid (data := data) rfl
  have travel := ((Travel.path pb.route).join (.path body.setup.route)).join
    (Travel.step body.call.start.rip body.call.call.step)
  have ids := (Scratch.still (body.setup.mem.trans pb.mem)).known known
  have range : replyAddr.toNat ≤ replyAddr.toNat ∧
      replyAddr.toNat + data.length ≤ headerEnd :=
    ⟨Nat.le_refl _,Nat.le_trans (Nat.add_le_add_left fits.2 _) (by decide)⟩
  obtain ⟨z,r₂,second,io₂,e,ret,resident,kept⟩ :=
    inboundReply io₁ travel body.call (body.sp.trans read.sp) ids range
  obtain ⟨v',pv,reading,rc,count,loc⟩ :=
    body.restore k.input start.listening read table e fits.2 ret (.inl rfl)
  obtain ⟨t,into,change,entry⟩ := enterParser k.input start.listening reading rc count loc fits
    (by rw [pv.mem]; exact resident)
  have same := (Scratch.still pv.mem).join (.stack change)
  exact ⟨t,r₂,(first.join second).after (.path (pv.route.join into.forget)),io₂,entry,same.known kept⟩

end JobChannel.Controller.Slot2
