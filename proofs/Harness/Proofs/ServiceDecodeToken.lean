import Harness.Proofs.ServiceDecodeTokenEscape
import Harness.Proofs.SpecSupport.Service.HistoryUTF8

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History
open Controller.UTF8
variable {bs xs ys tail pre acc r : Bytes} {ts us : Tokens} {k n : Nat} {b : UInt8}

theorem wsTwice (xs : Bytes) : ws (ws xs) = ws xs := by
  unfold ws
  induction xs with
  | nil => rfl
  | cons b xs ih => cases e : whitespace b <;> simp [e,ih]

theorem quoteSpan (valid : text (34::xs) = true) (enough : xs.length ≤ k)
    (read : quoteResult k (34::xs) = some (bs,tail)) :
    ∃ pre, 34::xs = pre ++ tail ∧ Segment pre [.str bs] ∧ text tail = true ∧ text bs = true := by
  have str := read
  rw [quotedString enough] at str
  obtain ⟨decoded,validTail⟩ := ToolsArgs.string_utf8 valid str
  change quotedTail k xs [] = some (bs,tail) at read
  obtain ⟨body,pad,eq,w,more⟩ := quotePrefix read
  rw [eq] at valid ⊢
  have bytes : text (34::body) = true :=
    ((textSplit (xs := 34::body) (c := 34) (ys := pad ++ tail) (by decide) (by decide)).mp valid).1
  refine ⟨34 :: (body ++ 34::pad),by rw [List.cons_append,List.append_assoc,List.cons_append],
    ⟨textAppend bytes (textAppend (xs := [34]) (by decide) (spacesOnly w).utf),?_⟩,validTail,decoded⟩
  intro n size rest us reads
  rw [List.length_cons,List.length_append,List.length_cons] at size
  have quoted := more n (by omega) (pad ++ rest)
  rw [wsAppend w] at quoted
  rw [List.cons_append,List.append_assoc,List.cons_append]
  refine .token (by intro bad; cases bad) (r := ws rest) ?_ (readsSame (wsTwice rest).symm reads)
  change Provider.next n (34 :: (body ++ 34 :: (pad ++ rest))) = some (.str bs, ws rest)
  simp [Provider.next,quoted,guard,decoded]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
