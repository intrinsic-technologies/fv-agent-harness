import Harness.Spec.Channel.Harness.Batch

/-! Same field order as the controller program (`core.elf`). The tool schemas and the task are
fixed in the controller image. -/
set_option autoImplicit false
namespace JobChannel.Harness

def literal (s : String) : Bytes := s.toUTF8.data.toList

def digit (n : Nat) := (if n < 10 then 48+n else 87+n).toUInt8

def escapeByte (b : UInt8) : Bytes :=
  if b.toNat < 32 then [92, 117, 48, 48, digit (b.toNat/16), digit (b.toNat%16)]
  else if b = 34 ∨ b = 92 then [92, b] else [b]

def escape (b : Bytes) := b.flatMap escapeByte

def quoted (b : Bytes) := [34] ++ escape b ++ [34]

theorem escape_bound (b : Bytes) : (escape b).length ≤ 6 * b.length := by
  unfold escape
  induction b with
  | nil => simp
  | cons x xs ih =>
    have hx : (escapeByte x).length ≤ 6 := by
      unfold escapeByte
      split
      · simp
      · split <;> simp
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

structure Config where
  task : Bytes
  instructions : Bytes
  model : Bytes
  effort : Bytes
  tools : Bytes
  deriving Repr, DecidableEq

def Config.start (c : Config) : Bytes :=
  literal r#"{"model":"# ++ quoted c.model ++
  literal r#","instructions":"# ++ quoted c.instructions ++
  literal r#","input":[{"type":"message","role":"user","content":[{"type":"input_text","text":"# ++
  quoted c.task ++ literal "}]}"

def Config.last (c : Config) : Bytes :=
  literal r#"],"tools":"# ++ c.tools ++
  literal r#","tool_choice":"auto","parallel_tool_calls":false,"reasoning":{"effort":"# ++
  quoted c.effort ++ literal "}}"

inductive Record where
  | message (body : Bytes)
  | call (c : Call) (result : Frame)
  deriving DecidableEq, Repr

def Record.item : Record → Item
  | .message b => .message b
  | .call c _ => .call c

def Record.outcome : Record → Option Frame
  | .message _ => none
  | .call _ f => some f

def Record.good : Record → Prop
  | .message _ => True
  | .call _ f => f.ok .result ∧ text f.body = true

def Record.json : Record → Bytes
  | .message b =>
    literal r#",{"type":"message","role":"assistant","content":[{"type":"output_text","text":"# ++
    quoted b ++ literal "}]}"
  | .call c out =>
    literal r#",{"type":"function_call","call_id":"# ++ quoted c.id ++
    literal r#","name":"# ++ quoted (literal c.tool.name) ++
    literal r#","arguments":"# ++ quoted c.args ++
    literal r#"},{"type":"function_call_output","call_id":"# ++ quoted c.id ++
    literal r#","output":"# ++ quoted out.body ++ literal "}"

def Item.reserve : Item → Nat
  | .message b => (Record.message b).json.length
  | .call c => (Record.call c ⟨0x80, []⟩).json.length + 6 * resultMax

def reserve (items : List Item) := (items.map Item.reserve).sum

def request (c : Config) (history : List Record) : Bytes :=
  c.start ++ history.flatMap Record.json ++ c.last

theorem Record.within {entry : Record} (h : entry.good) :
    entry.json.length ≤ entry.item.reserve := by
  cases entry with
  | message _ => exact Nat.le_refl _
  | call c out =>
    have bound : out.body.length ≤ resultMax := by
      have := h.1
      unfold Frame.ok at this
      simp only [Pipe.accepts] at this
      exact (of_decide_eq_true this).2
    have sub := escape_bound out.body
    simp only [Record.item, Item.reserve, Record.json, quoted, List.length_append,
      show escape [] = [] by rfl, List.length_nil]
    omega

end JobChannel.Harness
