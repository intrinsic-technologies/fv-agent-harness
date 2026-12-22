import Harness.Spec.Service.MainHeader
import Harness.Spec.Service.HistoryModel
import Harness.Spec.Service.Http
import Harness.Spec.Agent.Service

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Main
open _root_.JobChannel.Harness Harness.Spec.Runtime Disclosure
open Pipes (Tape)

structure Loop where
  history : History.State
  began : Nat
  turn : Nat
  remaining : Nat

def start (began : Nat) : Loop := ⟨History.initial,began,0,allowance⟩

def Loop.booked (s : Loop) (h : History.State) (wire : Bytes) : Loop :=
  ⟨h,s.began,s.turn+1,s.remaining-wire.length⟩

inductive Cursor where
  | init
  | header (s : Loop) (partialBytes : Bytes)
  | body (s : Loop) (n : Nat) (partialBytes : Bytes)
  | gate (s : Loop) (q : Bytes)
  | post (s : Loop) (q wire : Bytes)
  | write (resume : Option Loop) (pending body : Bytes)
  | cleanup (rc : Nat)
  | exit (rc : Nat)

inductive Signal where
  | hold (notice : Notice)
  | clock (now : Nat)
  | read (chunk : Bytes)
  | written (n : Nat)
  | exchange (o : Http.Outcomes)
  | fault (eof : Bool)
  | finish

structure Effect where
  next : Cursor
  event : Disclosure.Input := .tick .idle
  request : Bytes := []
  reply : Bytes := []

def unavailable : Cursor := .write none [0x12,0,0,0,0] []

def abort : Effect := { next := unavailable, event := .tick .unavailable }

def checkTime (enabled : Bool) (began now : Nat) : Bool :=
  enabled && began != 0 && began ≤ now

def examine (enabled : Bool) (s : Loop) (q : Bytes) (now : Nat) : Effect :=
  if checkTime enabled s.began now then
    let a := History.check s.history q
    if a.2 ≠ [] ∧ a.2.length ≤ s.remaining then
      { next := .post (s.booked a.1 a.2) q a.2, event := .send a.2 }
    else abort
  else abort

def consumeReply (decode : History.Decoder) (s : Loop) (raw : Bytes) : Effect :=
  if raw = [] then abort
  else
    let r := History.reply decode s.history raw
    if r.2 = [] then { next := unavailable, event := .response raw }
    else { next := .write (some {s with history := r.1}) (Frame.reply r.2).header r.2,
           event := .response raw }

def takeHeader (s : Loop) (xs chunk : Bytes) : Effect :=
  let bs := xs ++ chunk
  let pc := if bs.length < 5 then Cursor.header s bs else
    match parseHeader bs with
    | some n => .body s n []
    | none => unavailable
  { next := pc, request := chunk,
    event := if bs.length < 5 ∨ (parseHeader bs).isSome then .tick .idle else .tick .unavailable }

def takeQuery (s : Loop) (n : Nat) (xs chunk : Bytes) : Effect :=
  let bs := xs ++ chunk
  { next := if bs.length < n then .body s n bs else .gate s bs, request := chunk }

def resumeAfter : Option Loop → Cursor
  | none => .cleanup 1
  | some s =>
    if History.finished s.history then .cleanup 0
    else .header s []

def put (resume : Option Loop) (xs body : Bytes) (n : Nat) : Effect :=
  let suffix := xs.drop n
  let next := if suffix ≠ [] then Cursor.write resume suffix body
    else if body ≠ [] then .write resume body [] else resumeAfter resume
  { next, reply := xs.take n }

def advance (decode : History.Decoder) (key : Option Bytes) (pc : Cursor) : Signal → Effect
  | .hold notice => { next := pc, event := .tick notice }
  | .read bytes => match pc with
    | .header s xs => takeHeader s xs bytes
    | .body s n xs => takeQuery s n xs bytes
    | _ => { next := pc }
  | .clock now => match pc with
    | .init => { next := .header (start now) [] }
    | .gate s q => examine key.isSome s q now
    | _ => { next := pc }
  | .exchange o => match pc with
    | .post s _ wire => consumeReply decode s (Http.post (key.getD []) wire o)
    | _ => { next := pc }
  | .written n => match pc with
    | .write resume xs body => put resume xs body n
    | _ => { next := pc }
  | .fault eof => match pc with
    | .header _ xs => { next := .cleanup (if eof && xs.isEmpty then 0 else 1) }
    | .body .. | .write .. => { next := .cleanup 1 }
    | _ => { next := pc }
  | .finish => match pc with
    | .cleanup rc => { next := .exit rc }
    | _ => { next := pc }

def FitsCall : Cursor → Signal → Prop
  | .header _ xs, .read ys => 0 < ys.length ∧ xs.length + ys.length ≤ 5
  | .body _ n xs, .read ys =>
      0 < ys.length ∧ ys.length ≤ 4096 ∧ xs.length + ys.length ≤ n
  | .write _ xs _, .written n => 0 < n ∧ n ≤ min xs.length 4096
  | _, _ => True

structure Schedule where
  signal : Nat → Signal

def cursor (decode : History.Decoder) (key : Option Bytes) (sched : Schedule) : Nat → Cursor
  | 0 => .init
  | i+1 => (advance decode key (cursor decode key sched i) (sched.signal i)).next

def effect (decode : History.Decoder) (key : Option Bytes) (sched : Schedule) (i : Nat) :=
  advance decode key (cursor decode key sched i) (sched.signal i)

def bootKey (r : KernelRun) (k : Nat) : Option Bytes :=
  (Page.launch r k).1.map (fun a => a.headerValue.data.toList)

def receipts (j : Settings) (decode : History.Decoder) (key : Option Bytes)
    (sched : Schedule) (n : Nat) : Receipts :=
  fun p raw => ∃ i < n, ∃ r q wire o,
    cursor decode key sched i = .post r q wire ∧ sched.signal i = .exchange o ∧
    p = ⟨j.site,j.runId,r.turn-1,q,wire⟩ ∧ raw = Http.post (key.getD []) wire o ∧ raw ≠ []

structure Observed (decode : History.Decoder) (key : Option Bytes)
    (sched : Schedule) (log : Tape) (n : Nat) : Prop where
  size : ∀ i < n, FitsCall (cursor decode key sched i) (sched.signal i)
  ingress : ∀ i < n, (log i).event.incoming .request = (effect decode key sched i).request
  egress : ∀ i < n, (log i).event.out .reply = (effect decode key sched i).reply

def outcome (o : Http.Outcomes) : Bytes :=
  if o.started && o.began && o.sentHeader && o.sentBody then Http.response o.blocks else []

end JobChannel.HTTPS.Agent.ServiceElf.Main
