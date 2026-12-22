import Harness.Spec.Channel.Provider.Items
import Harness.Spec.Channel.Harness.Circuit

set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def tree (cfg : Config) (tools : Value) (history : List Record) : Value :=
  .obj [
    (literal "model",.str cfg.model),
    (literal "instructions",.str cfg.instructions),
    (literal "input",.arr (message "user" "input_text" cfg.task :: history.flatMap items)),
    (literal "tools",tools),
    (literal "tool_choice",.str (literal "auto")),
    (literal "parallel_tool_calls",.flag false),
    (literal "reasoning",.obj [(literal "effort",.str cfg.effort)])]

structure Fixed (cfg : Config) (schema : Value) : Prop where
  tools : cfg.tools = schema.encode
  array : ∃ xs, schema = .arr xs
  simple : schema.simple = true
  unique : schema.checked = true

variable {cfg : Config} {schema : Value} {history : List Record}

theorem tree_checked (fixed : Fixed cfg schema) (rs : List Record) :
    (tree cfg schema rs).checked = true := by
  simp only [tree,Value.checked,unique,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
    fixed.unique,message_checked,(history_checks rs).1,Bool.and_true]
  decide

private def head (cfg : Config) : Tokens :=
  [.leftObj,.str (literal "model"),.colon,.str cfg.model,
    .comma,.str (literal "instructions"),.colon,.str cfg.instructions,
    .comma,.str (literal "input"),.colon,.leftArr] ++
    (message "user" "input_text" cfg.task).render

private def beforeTools : Tokens := [.rightArr,.comma,.str (literal "tools"),.colon]

private def ending (cfg : Config) : Tokens :=
  [.comma,.str (literal "tool_choice"),.colon,.str (literal "auto"),
    .comma,.str (literal "parallel_tool_calls"),.colon,.flag false,
    .comma,.str (literal "reasoning"),.colon,.leftObj,.str (literal "effort"),
    .colon,.str cfg.effort,.rightObj,.rightObj]

theorem split_request (cfg : Config) (schema : Value) (rs : List Record) :
    (tree cfg schema rs).render = head cfg ++ restTokens (rs.flatMap items) ++ beforeTools ++
      schema.render ++ ending cfg := by
  simp only [tree,head,beforeTools,ending,restTokens,Value.render,join,
    List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,
    List.cons_append,List.nil_append]

theorem tree_simple (fixed : Fixed cfg schema) (rs : List Record) :
    (tree cfg schema rs).simple = true := by
  have h : (head cfg).all Token.simple = true := by
    simp only [head,message,Value.render,join,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.cons_append,List.nil_append]
    rfl
  have b : (ending cfg).all Token.simple = true := rfl
  have t : beforeTools.all Token.simple = true := rfl
  have s : schema.render.all Token.simple = true := fixed.simple
  simp only [Value.simple,split_request,List.all_append,h,b,t,s,(history_checks rs).2.1,
    Bool.and_self]

private theorem start (cfg : Config) : compact (head cfg) = cfg.start := by
  simp only [head,message,Value.render,join,List.map_cons,List.map_nil,List.flatMap_cons,
    List.flatMap_nil,List.cons_append,List.nil_append,compact,Token.encode,Config.start,
    List.append_assoc,List.append_nil]
  rfl

private theorem finish (cfg : Config) :
    compact beforeTools ++ cfg.tools ++ compact (ending cfg) = cfg.last := by
  simp only [beforeTools,ending,compact,List.flatMap_cons,List.flatMap_nil,Token.encode,
    Config.last,List.append_assoc,List.append_nil]
  rfl

theorem request_bytes (fixed : Fixed cfg schema) (rs : List Record) :
    request cfg rs = (tree cfg schema rs).encode := by
  have append (xs ys : Tokens) : compact (xs ++ ys) = compact xs ++ compact ys :=
    List.flatMap_append
  rw [Value.encode,split_request,request,← finish]
  simp only [append,start,(history_checks rs).2.2,fixed.tools,Value.encode,List.append_assoc]

theorem request_value (fixed : Fixed cfg schema) {parsed : Value}
    (h : document (request cfg history) = some parsed) : parsed = tree cfg schema history := by
  rw [request_bytes fixed] at h
  exact decoded (tree_simple fixed _) (tree_checked fixed _) h

end JobChannel.Provider
