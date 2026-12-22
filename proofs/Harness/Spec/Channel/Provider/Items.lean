import Harness.Spec.Channel.Provider.Compact

set_option autoImplicit false
namespace JobChannel.Provider
open _root_.JobChannel.Harness

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def message (role kind : String) (b : Bytes) : Value :=
  .obj [(literal "type",.str (literal "message")), (literal "role",.str (literal role)),
    (literal "content",.arr [.obj [(literal "type",.str (literal kind)),(literal "text",.str b)]])]

def items : Record → List Value
  | .message b => [message "assistant" "output_text" b]
  | .call c reply =>
    [.obj [(literal "type",.str (literal "function_call")),
      (literal "call_id",.str c.id), (literal "name",.str (literal c.tool.name)),
      (literal "arguments",.str c.args)],
     .obj [(literal "type",.str (literal "function_call_output")),
      (literal "call_id",.str c.id), (literal "output",.str reply.body)]]

def restTokens (xs : List Value) : Tokens :=
  (xs.map Value.render).flatMap (Token.comma :: ·)

theorem message_checked (role kind : String) (b : Bytes) :
    (message role kind b).checked = true := by
  simp only [message,Value.checked,unique,List.map_cons,List.all_cons,List.map_nil,
    List.all_nil,Bool.and_true]
  decide

theorem items_checked (r : Record) : (items r).all Value.checked = true := by
  cases r with
  | message => simp [items,message_checked]
  | call =>
    simp only [items,Value.checked,unique,List.map_cons,List.all_cons,List.map_nil,
      List.all_nil,Bool.and_true]
    decide

theorem items_simple (r : Record) : (restTokens (items r)).all Token.simple = true := by
  cases r <;> simp only [items,restTokens,message,Value.render,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,join,List.cons_append,List.nil_append] <;> rfl

theorem items_bytes (r : Record) : compact (restTokens (items r)) = r.json := by
  cases r <;> simp only [items,restTokens,message,Value.render,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,join,List.cons_append,List.nil_append,compact,
    Token.encode,Record.json,List.append_assoc,List.append_nil] <;> rfl

theorem tail_append (xs ys : List Value) :
    restTokens (xs ++ ys) = restTokens xs ++ restTokens ys := by
  simp only [restTokens,List.map_append,List.flatMap_append]

theorem history_checks (history : List Record) :
    (history.flatMap items).all Value.checked = true ∧
    (restTokens (history.flatMap items)).all Token.simple = true ∧
    compact (restTokens (history.flatMap items)) = history.flatMap Record.json := by
  induction history with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons r rs ih =>
    have append (xs ys : Tokens) : compact (xs ++ ys) = compact xs ++ compact ys :=
      List.flatMap_append
    simp only [List.flatMap_cons,tail_append,List.all_append,append,items_checked,items_simple,
      items_bytes,ih,Bool.and_self,and_self]

end JobChannel.Provider
