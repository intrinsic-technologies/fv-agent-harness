import Harness.Proofs.Controller.PassagePlan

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

theorem ReplaysBatch.follow (h : ReplaysBatch img ed cfg p₀ p r₀
    (Harness.prior history ++ Harness.ids items) items.length turn (transcript cfg history)
    requests commands net (Harness.serve items results))
    (b : Budget cfg turn fuel history) (limit : 5 ≤ turn)
    (valid : Harness.ValidBatch (Harness.prior history) items)
    (code : ControllerCode img ed) (next : Productive img ed cfg p₀ turn) :
    Realizes p r₀ requests commands
      (afterWork cfg turn history items net (Harness.serve items results)) := by
  obtain ⟨t,r,go,post⟩ := h
  cases status : Harness.serve items results with
  | stopped rc issued =>
    rw [status] at post
    obtain ⟨unused,io⟩ := post
    exact (Realizes.cut io rc).prepend go
  | finished rs tail =>
    rw [status] at post
    obtain ⟨io,progress⟩ := post
    have order := servedRows status
    rw [Harness.Work.sent,← order] at io
    obtain ⟨y,again,top⟩ := progress.again code.program limit b.available.1
    rw [← transcriptJoin] at top
    have prior : Harness.prior (history ++ rs) = Harness.prior history ++ Harness.ids items := by
      rw [Harness.prior_append,← order]
    rw [← prior] at top
    by_cases paid : Harness.requestCost (Harness.request cfg (history ++ rs)) ≤ turn
    · obtain ⟨z,path,send⟩ := top.send code.main b.available.1 paid
      exact ((next (b.next valid order paid) send io).calls).prepend (go.after (again.join path).forget)
    · rw [afterWork,unpaid paid]
      exact (Realizes.halt t io .limit).calls.prepend go

theorem entireTurn (io : AvailableIO r₀ requests commands net results)
    (start : Awaiting img ed cfg p₀ p (Harness.prior history) turn (transcript cfg history))
    (b : Budget cfg turn fuel history) (code : ControllerCode img ed)
    (got : Harness.parse .reply net = .got (.reply data) rest)
    (valid : Harness.validate (Harness.prior history) data = some items)
    (next : Productive img ed cfg p₀ turn) :
    Realizes p r₀ requests commands
      (Harness.afterReply cfg history turn net results (Harness.core cfg turn)) := by
  obtain ⟨ok,rfl⟩ := Harness.validate_exact valid
  rw [Harness.afterReply,got]
  simp only [Harness.Frame.reply,show ¬ (0x11 : UInt8) = 0x12 by decide,↓reduceIte,valid]
  by_cases empty : (Harness.commands items).isEmpty = true
  · rw [ite_eq_left empty]
    exact .halt p io _
  rw [ite_eq_right empty]
  by_cases ready : Harness.readyFor cfg history turn items
  case neg =>
    rw [ite_eq_right ready]
    exact .halt p io _
  rw [ite_eq_left ready]
  rw [(Harness.parse_exact got).2] at io
  obtain ⟨a,r₁,into,io₁,entry,known⟩ := entireReply io start code.main code.driver ok.2.2.2
  obtain ⟨t,post⟩ := Parsing.parse entry code.parser code.utf known ok (b.table ok)
  obtain ⟨u,gate⟩ := afterParse code.driver start.listening start.round b.available.1
    start.context.saved start.context.prompt start.context.constants entry post
  have outcome := gate.outcome (records := history) start.context.prompt.lastLen
  unfold Outcome at outcome
  rw [ite_eq_right empty,ite_eq_left ready] at outcome
  obtain ⟨admit_,rows,ctx⟩ := outcome
  obtain ⟨limit,fit⟩ := (agrees cfg history start.context.prompt.lastLen).mp ready
  have progress := Progress.start admit_ rows ctx fit
  have work := entireBatch io₁ progress code.program code.utf
  have produced := work.follow b limit ok code next
  exact produced.prepend (into.after ((parserTravel post.run).join admit_.flow.route.forget))

end JobChannel.Controller.Slot2
