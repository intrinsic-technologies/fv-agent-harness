import Harness.Spec.Channel.Harness.Authorization

set_option autoImplicit false
namespace JobChannel.Harness

def replyPipe (answers : List Bytes) := answers.flatMap fun a => (Frame.reply a).bytes

def issuedBy (c : Call) (b : Bytes) : Prop :=
  ∃ items seen, ValidBatch seen items ∧ b = serialize items ∧ c ∈ commands items

private theorem peel_reply {items : List Item} {seen : List Bytes} {raw : Bytes}
    {answers : List Bytes} (valid : ValidBatch seen items)
    (sizes : ∀ a ∈ answers, fits replyMax a.length)
    (eq : batchBytes items ++ raw = replyPipe answers) :
    ∃ tail, answers = serialize items :: tail ∧ raw = replyPipe tail := by
  cases answers with
  | nil =>
    have len := congrArg List.length eq
    simp [batchBytes, replyPipe, Frame.bytes, Frame.header, le32] at len
  | cons b bs =>
    have good (x : Bytes) (h : fits replyMax x.length) : (Frame.reply x).ok .reply := by
      simp only [Frame.ok, Frame.reply, Pipe.accepts]
      exact decide_eq_true (Or.inl ⟨trivial, h⟩)
    obtain ⟨frameEq, tailEq⟩ := encoding_unique (good _ valid.2.2.2)
      (good b (sizes _ (by simp))) (t := replyPipe bs) eq
    have bodyEq : serialize items = b := congrArg Frame.body frameEq
    exact ⟨bs, by rw [bodyEq], tailEq⟩

theorem Authorized.origins {cfg : Config} {n : Nat} {h : List Record} {net results : Bytes}
    {out : List Output} (auth : Authorized cfg n h net results out)
    (answers : List Bytes) (sizes : ∀ a ∈ answers, fits replyMax a.length)
    (eq : net = replyPipe answers) (c : Call) (mem : Output.command c ∈ out) :
    ∃ a ∈ answers, issuedBy c a := by
  induction auth generalizing answers with
  | silent | last => simp at mem
  | @interrupted fuel hist items rest results issued _ valid _ sub =>
    obtain ⟨tail, rfl, _⟩ := peel_reply valid sizes eq
    simp [written] at mem
    exact ⟨_, List.mem_cons_self, items, _, valid, rfl, sub.subset mem⟩
  | @round fuel hist records rest tail out _ valid _ _ _ _ ih =>
    obtain ⟨more, rfl, nextNet⟩ := peel_reply valid sizes eq
    simp [written] at mem
    rcases mem with now | later
    · exact ⟨_, List.mem_cons_self, _, _, valid, rfl, now⟩
    · obtain ⟨a, hm, source⟩ := ih more (List.forall_mem_cons.mp sizes).2 nextNet later
      exact ⟨a, List.mem_cons_of_mem _ hm, source⟩

end JobChannel.Harness
