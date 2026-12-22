import Harness.Proofs.ProcessCoreAssembly
import Harness.Proofs.ProcessCoreBatch
import Harness.Proofs.ProcessCoreRequest
import Harness.Proofs.ProcessCoreTerminal

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open Harness.Spec.Runtime JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Controller.Writing JobChannel.Controller.Parsing
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open scoped JobChannel.Controller.Slot2
open Core (CPU)

variable {P : Prop} {r : KernelRun} {k n turn fuel : Nat} {ed : Edition}
  {a s origin : CPU} {q : Ports} {data : Bytes} {cfg : Harness.Config}
  {items : List Harness.Item} {history : List Harness.Record}

theorem Missing.nextTurn (h : Missing r k n P a q) (run : Replay r k n ed P)
    (p : Awaiting (Built.image ed) ed cfg origin s (Harness.prior history) turn
      (Dispatch.transcript cfg history))
    (b : Budget cfg turn fuel history) (code : ControllerCode (Built.image ed) ed)
    (entry : ParserEntry (Built.image ed) s a (Dispatch.transcript cfg history) data)
    (known : Known a (Harness.prior history))
    (valid : Harness.validate (Harness.prior history) data = some items) :
    ∃ (rs : List Harness.Record) (t : CPU) (q' : Ports),
      Budget cfg (turn - Harness.requestCost (Harness.request cfg (history ++ rs))) turn
        (history ++ rs) ∧
      Sending (Built.image ed) ed cfg origin t (Harness.prior (history ++ rs))
        (turn - Harness.requestCost (Harness.request cfg (history ++ rs)))
        (Dispatch.transcript cfg (history ++ rs)) ∧ Missing r k n P t q' := by
  obtain ⟨ok,rfl⟩ := Harness.validate_exact valid
  obtain ⟨t,post⟩ := Parsing.parse entry code.parser code.utf known ok (b.table ok)
  have parsed := h.travel run (parserChecked post.checked)
  obtain ⟨u,gate⟩ := afterParse code.driver p.listening p.round b.available.1
    p.context.saved p.context.prompt p.context.constants entry post
  have outcome := gate.outcome (records := history) p.context.prompt.lastLen
  unfold Outcome at outcome
  by_cases empty : (Harness.commands items).isEmpty = true
  · rw [ite_eq_left empty] at outcome
    exact (parsed.endAt run outcome).elim
  rw [ite_eq_right empty] at outcome
  by_cases ready : Harness.readyFor cfg history turn items
  · rw [ite_eq_left ready] at outcome
    obtain ⟨admitted,rows,ctx⟩ := outcome
    obtain ⟨limit,fit⟩ := (agrees cfg history p.context.prompt.lastLen).mp ready
    have first := Progress.start admitted rows ctx fit
    obtain ⟨rs,_,last,order,progress,more⟩ :=
      (parsed.travel run admitted.flow.route).batch run first code.program code.utf
    obtain ⟨y,go,top⟩ := progress.again code.program limit b.available.1
    have prior : Harness.prior (history ++ rs) = Harness.prior history ++ Harness.ids items := by
      rw [Harness.prior_append,← order]
    change Top (Built.image ed) ed cfg origin y (Harness.prior history ++ Harness.ids items)
      (turn-5) (transcript cfg history ++ rs.flatMap Harness.Record.json) at top
    rw [← transcriptJoin,← prior] at top
    by_cases paid : Harness.requestCost (Harness.request cfg (history ++ rs)) ≤ turn
    · obtain ⟨z,path,send⟩ := top.send code.main b.available.1 paid
      exact ⟨rs,z,last,b.next ok order paid,send,more.travel run (go.join path)⟩
    · obtain ⟨z,exit⟩ := top.noSend code.main code.driver limit b.available.1 paid
      exact ((more.travel run go).endAt run exit).elim
  · rw [ite_eq_right ready] at outcome
    exact (parsed.endAt run outcome).elim

theorem Missing.impossible (h : Missing r k n P s q) (run : Replay r k n ed P)
    (b : Budget cfg turn fuel history)
    (p : Sending (Built.image ed) ed cfg origin s (Harness.prior history) turn
      (Dispatch.transcript cfg history)) : False := by
  induction fuel using Nat.strongRecOn generalizing turn history s q with
  | ind fuel ih =>
    have code := Slot2.controllerCode ed
    obtain ⟨w,q₁,wait,read⟩ := h.sendRequest run p code.main code.driver
    obtain ⟨bytes,t,q₂,entry,known,parse⟩ := read.receiveReply run wait code.main code.driver
    cases valid : Harness.validate (Harness.prior history) bytes with
    | some rows =>
      obtain ⟨_,_,_,next,send,more⟩ := parse.nextTurn run wait b code entry known valid
      exact ih _ b.less more next send
    | none =>
      obtain ⟨_,bad⟩ := Parsing.rejectsMalformed code.parser code.utf
        entry known b.distinct b.available.2 valid
      obtain ⟨_,exit⟩ := bad.exit wait entry code.driver
      exact parse.endAt run exit

theorem controllerDispatch : ControllerDispatch := by
  intro r k n ed forms trace transport supported visits
  have run : Replay r k n ed True :=
    ⟨trace,visits.trivial,fun p step => p.execute trace transport supported step,
      terminal trace transport supported,fun _ => True.intro⟩
  intro i p q idle pos send
  exact dispatch_of_contradiction (ed := ed) trace
    (fun first h => h.impossible run (Budget.initial first.requestSize) first) idle pos send

end JobChannel.HTTPS.Agent.ProcessCore
