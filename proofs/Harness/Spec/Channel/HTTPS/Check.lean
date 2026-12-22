import Harness.Spec.Channel.HTTPS.Interface

/-! No TLS inference is made from the data. The checker only certifies the
application contract. -/
set_option autoImplicit false
namespace JobChannel.HTTPS.Check
open _root_.JobChannel.Harness Provider

structure Turn where
  query : Bytes
  body : Bytes
  raw : Bytes
  compact : Bytes
  commands : Bytes
  results : Bytes
  deriving DecidableEq

def Listed (ts : List Turn) (p : Post) (raw : Bytes) : Prop :=
  ∃ t, ts[p.turn]? = some t ∧ t.query = (Frame.request p.query).bytes ∧
    t.body = p.body ∧ raw = t.raw

variable {j : Settings} {s b : Book} {res : Bytes} {t : Turn} {ts : List Turn}
  {rs : List Record}

def close (j : Settings) (s : Book) (rs : List Record) (t : Turn) : Option Book :=
  let p := s.next j rs t.body
  let mid := s.send rs p
  match decode j.cfg.model t.raw with
  | none => none
  | some a =>
    if (prior mid.history ++ ids a.items).Nodup ∧
        t.compact = batchBytes a.items ∧
        t.commands = stream ((commands a.items).map Call.frame) ∧
        (commands a.items = [] → t.results = []) then
      some (mid.accept p t.raw a)
    else none

def Step (j : Settings) (s : Book) (res : Bytes) (t : Turn) (b : Book) : Prop :=
  ∃ rs a, let p := s.next j rs t.body
          let mid := s.send rs p
          Permit j s rs t.body ∧ res = resultStream rs ∧
          t.query = (Frame.request p.query).bytes ∧
          Return j (fun r raw => r = p ∧ raw = t.raw) mid p t.raw a ∧
          t.compact = batchBytes a.items ∧
          t.commands = stream ((commands a.items).map Call.frame) ∧
          (commands a.items = [] → t.results = []) ∧ b = mid.accept p t.raw a

theorem Step.session (h : Step j s res t b) (old : Session j (Listed ts) s)
    (atIndex : ts[s.log.length]? = some t) : Session j (Listed ts) b := by
  obtain ⟨rs,a,perm,_,q,ret,_,_,_,rfl⟩ := h
  exact (old.send perm).accept ⟨ret.reading,⟨t,atIndex,q,rfl,rfl⟩,ret.parsed,ret.fresh⟩

theorem Step.length (h : Step j s res t b) : b.log.length = s.log.length + 1 := by
  obtain ⟨rs,a,_,_,_,_,_,_,_,rfl⟩ := h
  simp [Book.send, Book.accept]

end JobChannel.HTTPS.Check
