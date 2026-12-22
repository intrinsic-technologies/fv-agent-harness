import Harness.Spec.Channel.HTTPS.Check

set_option autoImplicit false
namespace JobChannel.HTTPS.Check
open _root_.JobChannel.Harness Provider

inductive Path (j : Settings) : Book → Bytes → List Turn → Book → Prop where
  | nil (s : Book) (res : Bytes) : Path j s res [] s
  | cons {s b e : Book} {res : Bytes} {t : Turn} {ts : List Turn} :
      Step j s res t b → Path j b t.results ts e → Path j s res (t :: ts) e

variable {j : Settings} {s b : Book} {res : Bytes} {ts : List Turn}

theorem Path.session {all : List Turn} (h : Path j s res ts b)
    (baseSession : Session j (Listed all) s) (rest : all.drop s.log.length = ts) :
    Session j (Listed all) b ∧ b.log.length = s.log.length + ts.length := by
  induction h with
  | nil => exact ⟨baseSession,rfl⟩
  | @cons s c e res t ts first more ih =>
    have index : all[s.log.length]? = some t := by
      have atHead := congrArg List.head? rest
      simpa using atHead
    have tail : all.drop c.log.length = ts := by
      rw [first.length,← List.drop_drop,rest]
      rfl
    obtain ⟨run,count⟩ := ih (first.session baseSession index) tail
    rw [first.length] at count
    refine ⟨run,?_⟩
    rw [count,List.length_cons]
    omega

def finished (s : Book) : Bool :=
  match s.phase with
  | .done => true
  | _ => false

def agrees (j : Settings) (ts : List Turn) (s : Book) : Prop :=
  let raw := ts.flatMap Turn.compact
  let results := ts.flatMap Turn.results
  raw = replyPipe (received s) ∧
  ts.flatMap Turn.query = requests s ∧
  requests s = planned j.cfg raw results .request ∧
  ts.flatMap Turn.commands = planned j.cfg raw results .command ∧
  (agent j.cfg raw results).exit = .done

instance (j : Settings) (ts : List Turn) (s : Book) : Decidable (agrees j ts s) := by
  unfold agrees
  infer_instance

structure Checked (j : Settings) (ts : List Turn) (b : Book) : Prop where
  steps : Path j emptyBook [] ts b
  run : Session j (Listed ts) b
  done : b.phase = .done
  count : b.log.length = ts.length
  exactWires : agrees j ts b
  safety : Assurance j (Listed ts) b (ts.flatMap Turn.compact) (ts.flatMap Turn.results)
    (ts.flatMap Turn.commands)

end JobChannel.HTTPS.Check
