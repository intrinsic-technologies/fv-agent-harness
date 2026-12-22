import Harness.Spec.Channel.HTTPS.History
import Harness.Spec.Deployment


/-! The trusted interface is the service program and the delivery of a
response on its HTTPS request. The request index and run identifier are
local labels, not HTTP fields. -/
set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness Provider

structure Endpoint where
  method : Bytes
  host : Bytes
  port : Nat
  path : Bytes
  deriving DecidableEq, Repr

def responses [deployment : Harness.Spec.Deployment] : Endpoint :=
  ⟨literal "POST",deployment.host,443,literal "/v1/responses"⟩

structure Settings where
  site : Endpoint
  runId : Bytes
  cfg : Config
  schema : Value

structure Post where
  site : Endpoint
  runId : Bytes
  turn : Nat
  query : Bytes
  body : Bytes
  deriving DecidableEq, Repr

structure Delivery where
  post : Post
  raw : Bytes
  answer : Answer

inductive Phase where
  | ready (owed : List Item)
  | reading (post : Post)
  | done

def Phase.inFlight : Phase → List Post
  | .reading p => [p]
  | .ready _ => []
  | .done => []

structure Book where
  log : List Post
  replies : List Delivery
  history : List Record
  past : List Value
  phase : Phase

def emptyBook : Book := ⟨[],[],[],[],.ready []⟩

def allowance : Nat := 32 * 1024 * 1024
def charged (log : List Post) := (log.map fun p => p.body.length).sum
def received (s : Book) := s.replies.map fun r => r.answer.body
def requests (s : Book) := s.log.flatMap fun p => (Frame.request p.query).bytes

def Book.next (s : Book) (j : Settings) (rs : List Record) (wire : Bytes) : Post :=
  ⟨j.site,j.runId,s.log.length,request j.cfg (s.history ++ rs),wire⟩

def Book.send (s : Book) (rs : List Record) (p : Post) : Book :=
  ⟨s.log ++ [p],s.replies,s.history ++ rs,s.past ++ outputs rs,.reading p⟩

def Book.accept (s : Book) (p : Post) (raw : Bytes) (a : Answer) : Book :=
  ⟨s.log,s.replies ++ [⟨p,raw,a⟩],s.history,s.past ++ a.output,
    if (commands a.items).isEmpty then .done else .ready a.items⟩

structure Permit (j : Settings) (s : Book) (rs : List Record) (body : Bytes) : Prop where
  ready : s.phase = .ready (rs.map Record.item)
  results : ∀ r ∈ rs, r.good
  querySize : fits requestMax (request j.cfg (s.history ++ rs)).length
  entitySize : fits (4*replyMax) body.length
  space : charged s.log + body.length ≤ allowance
  spliced : Splice j.cfg j.schema (s.past ++ outputs rs) body

/-- `reply` names the response events supplied by HTTPS. It does not
supply successful decoding, freshness or a policy judgment. -/
abbrev Receipts := Post → Bytes → Prop

structure Return (j : Settings) (reply : Receipts) (s : Book) (p : Post) (raw : Bytes)
    (a : Answer) : Prop where
  reading : s.phase = .reading p
  channel : reply p raw
  parsed : decode j.cfg.model raw = some a
  fresh : (prior s.history ++ ids a.items).Nodup

inductive Session (j : Settings) (reply : Receipts) : Book → Prop where
  | start : Session j reply emptyBook
  | send {s rs body} : Session j reply s → Permit j s rs body →
      Session j reply (s.send rs (s.next j rs body))
  | accept {s p raw a} : Session j reply s → Return j reply s p raw a →
      Session j reply (s.accept p raw a)

variable {j : Settings} {reply : Receipts} {s : Book}

theorem Session.checked (ok : Session j reply s) : s.past.all Value.checked = true := by
  induction ok with
  | start => rfl
  | send _ _ ih => simp only [Book.send,List.all_append,ih,outputs_checked,Bool.and_self]
  | accept _ h ih =>
    simp only [Book.accept,List.all_append,ih,(decode_sound h.parsed).checked,Bool.and_self]

theorem Session.budget (ok : Session j reply s) :
    s.log.map Post.turn = List.range s.log.length ∧ charged s.log ≤ allowance := by
  induction ok with
  | start => exact ⟨rfl,Nat.zero_le _⟩
  | accept _ _ ih => exact ih
  | send _ h ih =>
    simp only [Book.send,Book.next,List.length_append,List.length_cons,List.length_nil,
      List.map_append,List.map_cons,List.map_nil,ih.1,List.range_succ,charged,List.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero]
    exact ⟨trivial,h.space⟩

theorem Session.aligned (ok : Session j reply s) :
    s.replies.map Delivery.post ++ s.phase.inFlight = s.log := by
  induction ok with
  | start => rfl
  | send _ h ih =>
    rw [h.ready,Phase.inFlight,List.append_nil] at ih
    simp only [Book.send,Phase.inFlight,ih]
  | accept _ h ih =>
    rw [h.reading,Phase.inFlight] at ih
    simp only [Book.accept,List.map_append,List.map_cons,List.map_nil]
    split <;> simpa only [Phase.inFlight,List.append_nil] using ih

theorem Session.ordered (ok : Session j reply s) :
    (s.replies.map fun d => d.post.turn) = List.range s.replies.length := by
  have h := ok.budget.1
  conv at h => lhs; arg 2; rw [← ok.aligned]
  rw [List.map_append,List.map_map] at h
  have bound : s.replies.length ≤ s.log.length := by
    rw [← ok.aligned,List.length_append,List.length_map]
    exact Nat.le_add_right _ _
  have eq := congrArg (List.take s.replies.length) h
  rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),
    List.take_range,Nat.min_eq_left bound] at eq
  exact eq

end JobChannel.HTTPS
