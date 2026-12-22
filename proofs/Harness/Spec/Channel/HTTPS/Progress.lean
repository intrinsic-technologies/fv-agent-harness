import Harness.Spec.Channel.HTTPS.Disclosure

set_option autoImplicit false
namespace JobChannel.HTTPS.Disclosure
open _root_.JobChannel.Harness

inductive Stage where
  | active (s : Book)
  | stopped (s : Book) (discarded : Option Bytes)

def Stage.book : Stage → Book
  | .active s | .stopped s _ => s

def Stage.messages : Stage → List Input
  | .active s => clear s none
  | .stopped s r => clear s r

def Stage.out : Stage → Bytes
  | .active s => replyPipe (received s)
  | .stopped s _ => supply s.replies

def ready : Stage := .active emptyBook

def Next (old more data : Bytes) := more <+: data.drop old.length

theorem Next.grow {old more data : Bytes} (h : Next old more data) (prev : old <+: data) :
    old ++ more <+: data := by
  obtain ⟨tail,rfl⟩ := prev
  unfold Next at h
  rw [List.drop_left] at h
  obtain ⟨rest,eq⟩ := h
  exact ⟨rest,by rw [List.append_assoc,eq]⟩

inductive Move (cfg : Settings) (peer : Receipts) (read : Bytes) :
    Stage → Input → Stage → Prop where
  | tick {u : Stage} {a : Notice} : Move cfg peer read u (.tick a) u
  | close {s : Book} : Move cfg peer read (.active s) (.tick .unavailable) (.stopped s none)
  | submit {s : Book} {rs : List Record} {body : Bytes} :
      Permit cfg s rs body →
      Next (requests s) (Frame.request (request cfg.cfg (s.history ++ rs))).bytes read →
      Move cfg peer read (.active s) (.send body) (.active (s.send rs (s.next cfg rs body)))
  | deliver {s : Book} {p : Post} {raw : Bytes} {a : Answer} :
      Return cfg peer s p raw a →
      Move cfg peer read (.active s) (.response raw) (.active (s.accept p raw a))
  | reject {s : Book} {p : Post} {raw : Bytes} :
      s.phase = .reading p →
      Move cfg peer read (.active s) (.response raw) (.stopped s (some raw))

variable {cfg : Settings} {peer : Receipts} {read old more : Bytes}
  {u v : Stage} {a : Input} {xs : List Input}

theorem Move.endOnce {s : Book} {last : Option Bytes}
    (step : Move cfg peer read (.stopped s last) a v) :
    v = .stopped s last ∧ ∃ b, a = .tick b := by
  cases step
  exact ⟨rfl,_,rfl⟩

theorem Move.messages (h : Move cfg peer read u a v) :
    u.messages ++ (asMessage a).toList = v.messages := by
  cases h with
  | tick | close => simp [asMessage,Stage.messages]
  | submit permit _ =>
    simp only [Stage.messages,clear,permit.ready,final,Book.send,asMessage]
    simp [Book.next]
  | @deliver s p raw answer ok =>
    simp only [Stage.messages,clear,ok.reading,final,Book.accept,frames,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,asMessage]
    by_cases empty : (commands answer.items).isEmpty = true <;> simp [empty,List.append_assoc]
  | reject waiting => simp [Stage.messages,clear,waiting,final,asMessage,List.append_assoc]

theorem Move.output (h : Move cfg peer read u a v) : u.out <+: v.out := by
  cases h with
  | tick | submit => exact List.prefix_rfl
  | close | reject => exact List.prefix_append _ _
  | deliver =>
    simp only [Stage.out,Book.accept,received,replyPipe,List.map_append,List.flatMap_append]
    exact List.prefix_append _ _

structure Consistent (cfg : Settings) (peer : Receipts) (u : Stage)
    (read sent : Bytes) (xs : List Input) : Prop where
  valid : Session cfg peer u.book
  inputs : requests u.book <+: read
  outputs : sent <+: u.out
  log : xs.filterMap asMessage = u.messages

theorem Consistent.advance (prev : Consistent cfg peer u read old xs)
    (h : Move cfg peer read u a v) :
    Consistent cfg peer v read old (xs ++ [a]) := by
  refine ⟨?_,?_,prev.outputs.trans h.output,?_⟩
  · cases h with
    | tick | close | reject => exact prev.valid
    | submit p _ => exact .send prev.valid p
    | deliver ret => exact .accept prev.valid ret
  · cases h with
    | tick | close | reject | deliver => exact prev.inputs
    | submit _ next =>
      simpa only [Stage.book,Book.send,Book.next,requests,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,List.append_nil] using next.grow prev.inputs
  · rw [List.filterMap_append,prev.log,← h.messages]
    cases e : asMessage a <;> simp [e]

theorem Consistent.io (h : Consistent cfg peer u read old xs) :
    ServiceIO u.book read old ∧ Fits u.book xs := by
  refine ⟨⟨h.inputs,h.outputs.trans ?_⟩,?_⟩
  · cases u with
    | active => exact List.prefix_append _ _
    | stopped => exact List.prefix_rfl
  · obtain ⟨_,_,_,eq⟩ := h
    cases u with
    | active => exact ⟨none,eq⟩
    | stopped _ last => exact ⟨last,eq⟩

end JobChannel.HTTPS.Disclosure
