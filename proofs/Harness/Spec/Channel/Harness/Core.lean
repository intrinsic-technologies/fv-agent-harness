import Harness.Spec.Channel.Harness.Transcript

/-! An exhausted input here means EOF. The transfer layer models interruption inside a
logical operation. -/
set_option autoImplicit false
namespace JobChannel.Harness

inductive Exit where
  | done | bad | io | limit
  deriving DecidableEq, Repr

inductive Work where
  | stopped (rc : Exit) (issued : List Call)
  | finished (records : List Record) (tail : Bytes)
  deriving DecidableEq, Repr

def Work.push (r : Record) : Work → Work
  | .finished records tail => .finished (r :: records) tail
  | .stopped rc issued => .stopped rc (r.item.asCall.toList ++ issued)

def serve : List Item → Bytes → Work
  | [], stream => .finished [] stream
  | .message b :: items, stream => (serve items stream).push (.message b)
  | .call c :: items, stream =>
    match parse .result stream with
    | .partialFrame => .stopped .io [c]
    | .invalid => .stopped .bad [c]
    | .got frame tail =>
      if text frame.body then (serve items tail).push (.call c frame)
      else .stopped .bad [c]

def resultStream (records : List Record) :=
  (records.filterMap Record.outcome).flatMap Frame.bytes

def Work.agrees (items : List Item) (stream : Bytes) : Work → Prop
  | .stopped rc issued => (rc = .bad ∨ rc = .io) ∧ issued <+: commands items
  | .finished records tail =>
      items = records.map Record.item ∧ stream = resultStream records ++ tail ∧
      ∀ r ∈ records, r.good

private theorem stopped_head (items : List Item) (b : Bytes) (c : Call)
    (rc : Exit) (h : rc = .bad ∨ rc = .io) :
    Work.agrees (.call c :: items) b (.stopped rc [c]) :=
  ⟨h, ⟨commands items, rfl⟩⟩

private theorem push_agrees (r : Record) (items : List Item) (stream : Bytes)
    (w : Work) (h : w.agrees items stream) (good : r.good) :
    (w.push r).agrees (r.item :: items) (resultStream [r] ++ stream) := by
  cases w with
  | stopped rc issued =>
    obtain ⟨rcok, tail, he⟩ := h
    refine ⟨rcok, tail, ?_⟩
    cases r <;> simp [commands, Record.item, Item.asCall]
    all_goals exact he
  | finished records tail =>
    obtain ⟨rfl, rfl, rest⟩ := h
    refine ⟨rfl, ?_, List.forall_mem_cons.mpr ⟨good, rest⟩⟩
    cases r <;> simp [resultStream, Record.outcome, List.filterMap_cons]

theorem serve_agrees (items : List Item) (stream : Bytes) :
    (serve items stream).agrees items stream := by
  induction items generalizing stream with
  | nil => exact ⟨rfl, rfl, by simp⟩
  | cons item items ih =>
    cases item with
    | message b => exact push_agrees (.message b) items stream _ (ih stream) trivial
    | call c =>
      rw [serve]
      cases hp : parse .result stream with
      | partialFrame => exact stopped_head _ _ _ _ (Or.inr rfl)
      | invalid => exact stopped_head _ _ _ _ (Or.inl rfl)
      | got frame tail =>
        obtain ⟨valid, eq⟩ := parse_exact hp
        simp only
        split
        · rename_i ok
          rw [eq]
          simpa [resultStream, Record.item, Record.outcome, List.filterMap_cons] using
            push_agrees (.call c frame) items tail _ (ih tail) ⟨valid, ok⟩
        · exact stopped_head _ _ _ _ (Or.inl rfl)

inductive Output where
  | request (body : Bytes)
  | command (c : Call)
  deriving Repr, DecidableEq

def Output.pipe : Output → Pipe
  | .request _ => .request
  | .command _ => .command

def Output.frame : Output → Frame
  | .request b => .request b
  | .command c => c.frame

structure Plan where
  writes : List Output
  exit : Exit
  deriving Repr, DecidableEq

def halt (rc : Exit) : Plan := ⟨[], rc⟩

def Plan.prepend (out : List Output) (plan : Plan) : Plan :=
  ⟨out ++ plan.writes, plan.exit⟩

def written (cmds : List Call) : List Output := cmds.map Output.command

def prior (history : List Record) : List Bytes := ids (history.map Record.item)

/-- Bytes available on the request pipe, including every five-byte frame header. -/
def requestAllowance : Nat := 32 * 1024 * 1024

def requestCost (body : Bytes) : Nat := 5 + body.length

def affordable (remaining : Nat) (body : Bytes) : Prop :=
  fits requestMax body.length ∧ requestCost body ≤ remaining

instance (n : Nat) (body : Bytes) : Decidable (affordable n body) := by
  unfold affordable
  infer_instance

def readyFor (c : Config) (history : List Record) (remaining : Nat) (items : List Item) : Prop :=
  5 ≤ remaining ∧ (request c history).length + reserve items ≤ requestMax

instance (c : Config) (h : List Record) (n : Nat) (is' : List Item) :
    Decidable (readyFor c h n is') := by unfold readyFor; infer_instance

def afterReply (c : Config) (history : List Record) (remaining : Nat) (net results : Bytes)
    (next : List Record → Bytes → Bytes → Plan) : Plan :=
  match parse .reply net with
  | .partialFrame => halt .io
  | .invalid => halt .bad
  | .got frame rest =>
    if frame.tag = 0x12 then halt .io else
    match validate (prior history) frame.body with
    | none => halt .bad
    | some items =>
      if (commands items).isEmpty then halt .done else
      if readyFor c history remaining items then
        match serve items results with
        | .stopped rc issued => ⟨written issued, rc⟩
        | .finished records tail =>
          (next (history ++ records) rest tail).prepend (written (commands items))
      else halt .limit

def core (c : Config) (remaining : Nat) (history : List Record) (net results : Bytes) : Plan :=
  let q := request c history
  if affordable remaining q then
    let left := remaining - requestCost q
    (afterReply c history left net results (core c left)).prepend [.request q]
  else halt .limit
termination_by remaining
decreasing_by
  simp_all only [affordable, requestCost]
  omega

def agent (c : Config) (net results : Bytes) : Plan :=
  core c requestAllowance [] net results

theorem no_commands_on_rejection (c : Config) (history : List Record) (n : Nat)
    (net results : Bytes) (next : List Record → Bytes → Bytes → Plan) (f : Frame) (tail : Bytes)
    (got : parse .reply net = .got f tail) (normal : f.tag ≠ 0x12)
    (bad : validate (prior history) f.body = none) :
    afterReply c history n net results next = halt .bad := by simp [afterReply, got, normal, bad]

end JobChannel.Harness
