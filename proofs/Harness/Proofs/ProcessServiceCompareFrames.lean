import Harness.Proofs.ProcessServiceCompareSpec

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessServiceCompare

open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel (Bytes)
open JobChannel.Harness (Frame)

structure Shared (r : KernelRun) (k n : Nat) (s : KernelRun) (j m : Nat)
    (turn : Nat) (prior left right : Bytes) : Prop where
  frames : ∃ replies : List Bytes, replies.length = turn ∧
    (∀ xs ∈ replies, (Frame.reply xs).ok .reply) ∧
    prior = replies.flatMap fun xs => (Frame.reply xs).bytes
  first : Pipes.sent r k n .reply = prior ++ left
  second : Pipes.sent s j m .reply = prior ++ right

variable {r s : KernelRun} {k n j m turn : Nat} {prior left right body : Bytes}

theorem Shared.start :
    Shared r k n s j m 0 [] (Pipes.sent r k n .reply) (Pipes.sent s j m .reply) :=
  ⟨⟨[], rfl, by simp, rfl⟩, rfl, rfl⟩

theorem Shared.flip (a : Shared r k n s j m turn prior left right) :
    Shared s j m r k n turn prior right left :=
  ⟨a.frames, a.second, a.first⟩

theorem Shared.step (a : Shared r k n s j m turn prior
    ((Frame.reply body).bytes ++ left) ((Frame.reply body).bytes ++ right))
    (ok : (Frame.reply body).ok .reply) :
    Shared r k n s j m (turn + 1) (prior ++ (Frame.reply body).bytes) left right := by
  obtain ⟨replies, length, good, encoded⟩ := a.frames
  refine ⟨⟨replies ++ [body], by simp [length], ?_, ?_⟩, ?_, ?_⟩
  · intro b member
    rcases List.mem_append.mp member with old | last
    · exact good _ old
    · rw [List.mem_singleton.mp last]
      exact ok
  · rw [encoded, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · rw [a.first, List.append_assoc]
  · rw [a.second, List.append_assoc]

theorem Shared.compatible (a : Shared r k n s j m turn prior left right)
    (order : left <+: right ∨ right <+: left) : RepliesAgree r k n s j m := by
  simp only [RepliesAgree, a.first, a.second]
  rcases order with ⟨tail, eq⟩ | ⟨tail, eq⟩
  · exact .inl ⟨tail, by rw [List.append_assoc, eq]⟩
  · exact .inr (.inl ⟨tail, by rw [List.append_assoc, eq]⟩)

theorem Shared.parts (a : Shared r k n s j m turn prior left right)
    {whole : Bytes} (l : left <+: whole) (h : right <+: whole) :
    RepliesAgree r k n s j m :=
  a.compatible (List.prefix_or_prefix_of_prefix l h)

theorem agreementFlip (a : RepliesAgree s j m r k n) : RepliesAgree r k n s j m := by
  rcases a with l | h | l | h | l | h
  · exact .inr (.inl l)
  · exact .inl h
  · exact .inr (.inr (.inr (.inl l)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr (.inr l))))
  · exact .inr (.inr (.inr (.inr (.inl h))))

theorem replyTag (piece : left <+: (Frame.reply body).bytes) (nonempty : left ≠ []) :
    [0x11] <+: left := by
  have tag : [0x11] <+: (Frame.reply body).bytes :=
    ⟨JobChannel.le32 body.length ++ body, rfl⟩
  exact List.prefix_of_prefix_length_le tag piece (List.length_pos_iff.mpr nonempty)

theorem Shared.tag (a : Shared r k n s j m turn prior left right)
    (starts : [0x11] <+: left) : prior ++ [0x11] <+: Pipes.sent r k n .reply := by
  obtain ⟨tail, eq⟩ := starts
  exact ⟨tail, by rw [a.first, List.append_assoc, eq]⟩

theorem Shared.clock (a : Shared r k n s j m turn prior left right)
    (piece : left <+: [0x12,0,0,0,0]) (nonempty : left ≠ []) (normal : [0x11] <+: right)
    (rejected : ∃ reason, readClockRejected r k n prior reason)
    (passed : readClockPassed s j m prior) : replyClockFailure r k n s j m := by
  obtain ⟨replies, _, good, encoded⟩ := a.frames
  subst prior
  exact ⟨replies, left, good, rejected, passed, nonempty, piece, a.first, a.flip.tag normal⟩

end Harness.Proofs.ProcessServiceCompare
