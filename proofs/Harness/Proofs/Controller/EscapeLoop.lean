import Harness.Proofs.Controller.EscapeStep

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

open _root_.JobChannel.Harness (escape)

structure Encoded (img : ByteArray) (s t : X86.State σ) (d raw : Bytes) : Prop where
  flow : Along img s t 0xc3e escapeSP
  flag : octet t 12 = if d.length + (escape raw).length ≤ maxRequest then 1 else 0
  buf : d.length + (escape raw).length ≤ maxRequest → Buffer t (d ++ escape raw)

variable [Separate σ] [StackModel σ]

theorem encodeLoop (p : At img s (loopPoint i n) escapeSP) (f : Routines img ed)
    (r : Constants s ed) (l : Encoding s i n) (src : Stable s (gpr s 3) raw)
    (buf : Buffer s d) (len : i + raw.length = n) (small : n < 2^32) :
    ∃ t, Encoded img s t d raw := by
  induction raw generalizing i s d with
  | nil =>
    have last : i = n := len
    rw [loopPoint,ite_eq_left last] at p
    refine ⟨s,⟨p,.nil _,.still rfl⟩,?_,?_⟩
    · rw [l.flag,ite_eq_left last,ite_eq_left (show d.length + (escape []).length ≤ maxRequest from buf.size)]
    · intro _; simpa [escape] using buf
  | cons ch raw ih =>
    rw [List.length_cons] at len
    have lt : i < n := by omega
    have more := Nat.ne_of_lt lt
    rw [loopPoint,ite_eq_right more] at p
    have split : escape (ch :: raw) = Harness.escapeByte ch ++ escape raw := by
      rw [escape,List.flatMap_cons]; rfl
    obtain ⟨a,ha⟩ := escapeByte p f r l.bp src.first buf
    have la := l.move ha.fixed
    by_cases fit : d.length + (Harness.escapeByte ch).length ≤ maxRequest
    · obtain ⟨b,pb,lb,ptr,sp⟩ := advanceEncoding (ha.good fit) f la lt small
      have flow := ha.flow.extend pb sp
      have tail := src.rest.move flow.delta
      rw [← ha.fixed 3 (by decide),← ptr] at tail
      obtain ⟨t,q⟩ := ih flow.last (r.move flow.delta) lb tail
        (unchanged (ha.buf fit) pb.mem) (by omega)
      refine ⟨t,flow.join q.flow,?_,?_⟩
      · rw [split,List.length_append,q.flag,List.length_append,Nat.add_assoc]
      · rw [split,← List.append_assoc,List.length_append]
        intro ok
        exact q.buf (by rw [List.length_append,Nat.add_assoc]; exact ok)
    · have bad : ¬ d.length + (escape (ch :: raw)).length ≤ maxRequest := by
        rw [split,List.length_append]; omega
      have path := ha.flow
      rw [branch,ite_eq_right fit] at path
      exact ⟨a,path,by rw [la.flag,ite_eq_right more,ite_eq_right bad],fun ok => (bad ok).elim⟩

end Writing

end JobChannel.Controller
