import Harness.Proofs.ServiceDecodeDocPosition
import Harness.Proofs.ServiceDecodeDocMember
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools Provider _root_.JobChannel.HTTPS.Agent.ServiceElf.History
variable {raw bs xs ys rest tail key : Bytes} {ts us : Tokens} {v : Value}
  {a b d kind start j : Nat} {o : Atom.Output} {kids : List Kid} {child : Kid}

def labelTokens (kind : Nat) (key : Bytes) : Tokens :=
  if kind = 1 then [.str key,.colon] else []

def childTokens (kind : Nat) (r : Kid) : Tokens := labelTokens kind r.key ++ r.value.render

def prefixTokens (kind : Nat) (kids : List Kid) : Tokens :=
  Atom.opener kind :: kids.flatMap (fun r => childTokens kind r ++ [.comma])

structure Family (raw : Bytes) (kind start : Nat) (kids : List Kid) (j d : Nat) : Prop where
  le : start ≤ j
  tokens : Segment (slice raw start j) (prefixTokens kind kids)
  keys : kind = 1 → (kids.map Kid.key).Nodup
  deep : ∀ r ∈ kids, Deep d r.value

structure Before (raw : Bytes) (kind start : Nat) (kids : List Kid) (key : Bytes) (j d : Nat) : Prop where
  le : start ≤ j
  tokens : Segment (slice raw start j) (prefixTokens kind kids ++ labelTokens kind key)
  keys : kind = 1 → (kids.map Kid.key ++ [key]).Nodup
  deep : ∀ r ∈ kids, Deep d r.value

structure Leaf (raw : Bytes) (a b : Nat) (v : Value) (d : Nat) : Prop where
  tokens : TokenSpan (slice raw a b) v.render
  deep : Deep d v

theorem Family.init (pos : Position raw a xs) (ok : Atom.Sound xs o) (yes : o.descend = true) :
    Family raw o.kind a [] (raw.length-o.rest.length) d := by
  obtain ⟨_,span,lt⟩ := pos.atom ok
  exact ⟨Nat.le_of_lt lt,by rw [span]; exact (ok.openCase yes).2,by simp,by simp⟩

theorem slice_join (raw : Bytes) (ab : a ≤ b) (bj : b ≤ j) :
    slice raw a b ++ slice raw b j = slice raw a j := by
  unfold slice
  have eq : raw.drop b = (raw.drop a).drop (b-a) := by rw [List.drop_drop,Nat.add_sub_of_le ab]
  rw [eq,← List.take_add,show b-a+(j-b)=j-a by omega]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
