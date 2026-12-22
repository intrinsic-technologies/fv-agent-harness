import Harness.Spec.Channel.HTTPS.Progress
import Harness.Spec.Channel.HTTPS.Replay

/-! These are application sends and returns. Timing and the physical
realization of IO are separate. -/
set_option autoImplicit false
namespace JobChannel.HTTPS.Check
open _root_.JobChannel.Harness Disclosure

def exchange (ts : List Turn) : List Disclosure.Input :=
  ts.flatMap fun t => [.send t.body,.response t.raw]

inductive Conversation (j : Settings) (peer : Receipts) :
    Book → List Turn → Book → Prop where
  | nil (s : Book) : Conversation j peer s [] s
  | next {s mid b e : Book} {t : Turn} {ts : List Turn} :
      Move j peer (requests s ++ t.query) (.active s) (.send t.body) (.active mid) →
      Move j peer (requests s ++ t.query) (.active mid) (.response t.raw) (.active b) →
      requests b = requests s ++ t.query →
      replyPipe (received b) = replyPipe (received s) ++ t.compact →
      Conversation j peer b ts e → Conversation j peer s (t :: ts) e

variable {j : Settings} {s b : Book} {res : Bytes} {ts all : List Turn} {peer : Receipts}

theorem Path.moves (h : Path j s res ts b) (rest : all.drop s.log.length = ts) :
    Conversation j (Listed all) s ts b := by
  induction h with
  | nil => exact .nil _
  | @cons s c e res t ts first more ih =>
    have index : all[s.log.length]? = some t := by
      simpa using congrArg List.head? rest
    have tail : all.drop c.log.length = ts := by
      rw [first.length,← List.drop_drop,rest]
      rfl
    have next := ih tail
    obtain ⟨rs,a,perm,_,q,ret,compact,_,_,rfl⟩ := first
    refine .next (.submit perm ?_) (.deliver ⟨rfl,⟨t,index,q,rfl,rfl⟩,ret.parsed,ret.fresh⟩) ?_ ?_ next
    · rw [Next,List.drop_left,q]
      exact List.prefix_rfl
    · simp only [requests,Book.send,Book.accept,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,q]
    · simp only [replyPipe,received,Book.send,Book.accept,List.map_append,List.map_cons,List.map_nil,
        List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,compact]
      <;> rfl

theorem Conversation.content (h : Conversation j peer s ts b) :
    clear s none ++ exchange ts = clear b none := by
  induction h with
  | nil => simp [exchange]
  | @next s mid c e t ts send back _ _ _ ih =>
    have x : clear s none ++ [.send t.body] = clear mid none := send.messages
    have y : clear mid none ++ [.response t.raw] = clear c none := back.messages
    rw [← ih,← y,← x]
    simp [exchange,List.append_assoc]

theorem Checked.service (ok : Checked j ts b) :
    Conversation j (Listed ts) emptyBook ts b ∧ Fits b (exchange ts) := by
  have run := ok.steps.moves (all := ts) rfl
  refine ⟨run,none,?_⟩
  have eq : exchange ts = clear b none := run.content
  rw [← eq]
  clear eq
  suffices aux : ∀ xs, (exchange xs).filterMap asMessage = exchange xs from aux _
  intro xs
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    change (.send t.body :: .response t.raw :: exchange ts).filterMap asMessage =
      .send t.body :: .response t.raw :: exchange ts
    exact congrArg (fun l => .send t.body :: .response t.raw :: l) ih

end JobChannel.HTTPS.Check
