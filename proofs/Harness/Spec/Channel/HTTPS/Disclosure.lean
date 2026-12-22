import Harness.Spec.Channel.HTTPS.Interface

/-! Header construction, the boot credential and the authenticated peer are
inside the trusted service. -/
set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness Provider

namespace Disclosure

/-- One tick is one machine step. Time and the number of connections, retries
below HTTP, termination and failures are not hidden by this policy. -/
inductive Notice where
  | idle
  | connect
  | transfer
  | retry
  | closed
  | unavailable
  deriving DecidableEq, Repr

inductive Input where
  | tick (notice : Notice)
  | send (body : Bytes)
  | response (raw : Bytes)
  deriving DecidableEq, Repr

inductive Shape where
  | tick (notice : Notice)
  | send (length : Nat)
  | response (length : Nat)
  deriving DecidableEq, Repr

def shape : Input → Shape
  | .tick notice => .tick notice
  | .send body => .send body.length
  | .response raw => .response raw.length

def sent : Input → Option Bytes
  | .send b => some b
  | _ => none

def answered : Input → Option Bytes
  | .response b => some b
  | _ => none

def frames (ds : List Delivery) : List Input :=
  ds.flatMap fun d => [.send d.post.body,.response d.raw]

/-- The last POST may have failed during transmission, be waiting for
a reply or have received an unusable reply. -/
def final : Phase → Option Bytes → List Input
  | .reading p, r => .send p.body :: r.toList.map Input.response
  | .ready _, _ | .done, _ => []

def clear (s : Book) (last : Option Bytes) := frames s.replies ++ final s.phase last

def asMessage : Input → Option Input
  | .tick _ => none
  | .send b => some (.send b)
  | .response b => some (.response b)

def Fits (s : Book) (xs : List Input) :=
  ∃ last, xs.filterMap asMessage = clear s last

private theorem sent_frames (ds : List Delivery) :
    (frames ds).filterMap sent = (ds.map Delivery.post).map Post.body := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change d.post.body :: (frames ds).filterMap sent = _
    exact congrArg (d.post.body :: ·) ih

private theorem input_frames (ds : List Delivery) :
    (frames ds).filterMap answered = ds.map Delivery.raw := by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact congrArg (d.raw :: ·) ih

private theorem select (f : Input → Option Bytes) (skip : ∀ x, f (.tick x) = none)
    (xs : List Input) : xs.filterMap f = (xs.filterMap asMessage).filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.filterMap_cons,asMessage,skip] <;> simp [ih]

variable {s : Book} {xs : List Input} {cfg : Settings} {peer : Receipts}

theorem Fits.exact (stream : Fits s xs) (ok : Session cfg peer s) :
    xs.filterMap sent = s.log.map Post.body ∧
    s.replies.map Delivery.raw <+: xs.filterMap answered := by
  obtain ⟨last,eq⟩ := stream
  rw [select sent (fun _ => rfl),select answered (fun _ => rfl),eq,
    clear,List.filterMap_append,List.filterMap_append,sent_frames,input_frames,
    ← ok.aligned,List.map_append]
  refine ⟨?_,List.prefix_append _ _⟩
  cases s.phase <;> cases last <;> rfl

theorem Fits.budget (stream : Fits s xs) (ok : Session cfg peer s) :
    ((xs.filterMap sent).map List.length).sum ≤ allowance := by
  rw [(stream.exact ok).1,List.map_map]
  exact ok.budget.2

theorem Fits.atIndex (stream : Fits s xs) (ok : Session cfg peer s)
    {i : Nat} {body : Bytes} (h : (xs.filterMap sent)[i]? = some body) :
    ∃ p, s.log[i]? = some p ∧ p.body = body ∧ p.turn = i ∧
      p.site = cfg.site ∧ p.runId = cfg.runId ∧ Accounted cfg peer s.log p := by
  rw [(stream.exact ok).1,List.getElem?_map] at h
  obtain ⟨p,where_,rfl⟩ := Option.map_eq_some_iff.mp h
  have atLog := ok.sent p (List.mem_of_getElem? where_)
  have turn := congrArg (fun ps : List Nat => ps[i]?) ok.budget.1
  have lt := (List.getElem?_eq_some_iff.mp where_).choose
  simp only [List.getElem?_map,where_,Option.map_some,List.getElem?_range,lt] at turn
  exact ⟨p,where_,rfl,Option.some.inj turn,atLog.fixed.1,atLog.fixed.2.1,atLog⟩

end Disclosure
end JobChannel.HTTPS
