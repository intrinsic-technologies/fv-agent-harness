import Harness.Spec.Channel.HTTPS.Response
import Harness.Spec.Channel.Provider.Request

set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness Provider

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def result (id body : Bytes) : Value :=
  .obj [(literal "type", .str (literal "function_call_output")),
    (literal "call_id", .str id), (literal "output", .str body)]

def outputs (rs : List Record) : List Value :=
  rs.filterMap fun
    | .message _ => none
    | .call c f => some (result c.id f.body)

theorem outputs_checked (rs : List Record) : (outputs rs).all Value.checked = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | message => exact ih
    | call c f =>
      change (result c.id f.body :: outputs rs).all Value.checked = true
      rw [List.all_cons,ih,Bool.and_true]
      simp only [result,Value.checked,unique,List.map_cons,List.all_cons,List.map_nil,
        List.all_nil,Bool.and_true]
      decide

private theorem checked_field {fs : Members} {v : Value} {key : Bytes}
    (good : fs.all (fun kv => kv.2.checked) = true)
    (got : fs.lookup key = some v) : v.checked = true := by
  induction fs with
  | nil => contradiction
  | cons entry more ih =>
    obtain ⟨hd,rest⟩ := Bool.and_eq_true _ _ |>.mp good
    rcases entry with ⟨n,x⟩
    rw [List.lookup] at got
    split at got
    · cases got
      exact hd
    · exact ih rest got

theorem Accepted.checked {model raw : Bytes} {a : Answer} (ok : Accepted model raw a) :
    a.output.all Value.checked = true := by
  obtain ⟨fs,cert,_⟩ := ok.parsed
  have hh := cert.distinct
  rw [Value.checked,Bool.and_eq_true] at hh
  have out := checked_field hh.2 cert.output
  rw [Value.checked] at out
  exact out

/-- Config, endpoint and limits are public constants. The task and
transcripts may depend on the job. -/
def payload (cfg : Config) (schema : Value) (past : List Value) : Value :=
  .obj [
    (literal "model",.str cfg.model),
    (literal "instructions",.str cfg.instructions),
    (literal "input",.arr (message "user" "input_text" cfg.task :: past)),
    (literal "tools",schema),
    (literal "tool_choice",.str (literal "auto")),
    (literal "parallel_tool_calls",.flag false),
    (literal "reasoning",.obj [(literal "effort",.str cfg.effort)]),
    (literal "store",.flag false),
    (literal "stream",.flag false),
    (literal "include",.arr [.str (literal "reasoning.encrypted_content")]),
    (literal "max_output_tokens",.num (literal "4096"))]

variable {cfg : Config} {schema : Value} {past : List Value}

theorem payload_checked (fixed : Fixed cfg schema) (items : past.all Value.checked = true) :
    (payload cfg schema past).checked = true := by
  simp only [payload,Value.checked,unique,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
    fixed.unique,message_checked,items,Bool.and_true]
  decide

def opening (cfg : Config) : Tokens :=
  [.leftObj,.str (literal "model"),.colon,.str cfg.model,
    .comma,.str (literal "instructions"),.colon,.str cfg.instructions,
    .comma,.str (literal "input"),.colon,.leftArr] ++
    (message "user" "input_text" cfg.task).render

def closing (cfg : Config) (schema : Value) : Tokens :=
  [.rightArr,.comma,.str (literal "tools"),.colon] ++ schema.render ++
    [.comma,.str (literal "tool_choice"),.colon,.str (literal "auto"),
     .comma,.str (literal "parallel_tool_calls"),.colon,.flag false,
     .comma,.str (literal "reasoning"),.colon,.leftObj,.str (literal "effort"),
     .colon,.str cfg.effort,.rightObj,.comma,.str (literal "store"),.colon,.flag false,
     .comma,.str (literal "stream"),.colon,.flag false,
     .comma,.str (literal "include"),.colon,.leftArr,
     .str (literal "reasoning.encrypted_content"),.rightArr,
     .comma,.str (literal "max_output_tokens"),.colon,.num (literal "4096"),.rightObj]

theorem render_payload (cfg : Config) (schema : Value) (past : List Value) :
    (payload cfg schema past).render =
      opening cfg ++ restTokens past ++ closing cfg schema := by
  simp only [payload,opening,closing,restTokens,Value.render,join,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.cons_append,List.nil_append]

/-- The trusted service retains the original object slices, so requiring
canonical whitespace or escape spelling for them would exclude ordinary
provider responses. -/
def Splice (cfg : Config) (schema : Value) (past : List Value) (body : Bytes) : Prop :=
  text body = true ∧ Reads body.length body
    (opening cfg ++ restTokens past ++ closing cfg schema)

theorem Splice.unique {body : Bytes} (splice : Splice cfg schema past body)
    (fixed : Fixed cfg schema) (items : past.all Value.checked = true)
    {v : Value} (reads : Reads body.length body v.render) (checked : v.checked = true) :
    v = payload cfg schema past := by
  apply interpretation reads _ checked (payload_checked fixed items)
  rw [render_payload]
  exact splice.2

end JobChannel.HTTPS
