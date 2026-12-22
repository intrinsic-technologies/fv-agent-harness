import Harness.Proofs.ProcessOrderingSpec

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessOrdering

open Harness.Spec.Headline
open JobChannel (Bytes fits replyMax)
open JobChannel.Harness JobChannel.HTTPS JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition owner)

structure Turn where
  query : Bytes
  raw : Bytes
  answer : Answer

def Turn.request (d : Turn) := Frame.request d.query
def Turn.body (d : Turn) := d.answer.body
def Turn.calls (d : Turn) := commands d.answer.items

structure Valid (ed : Edition) (d : Turn) : Prop where
  input : d.request.ok .request
  parsed : JobChannel.HTTPS.decode (owner ed).model d.raw = some d.answer

structure Series (ed : Edition) (input : Bytes) (raw : List Bytes) (out : Bytes)
    (ds : List Turn) : Prop where
  valid : ∀ d ∈ ds, Valid ed d
  requests : stream (ds.map Turn.request) <+: input
  physical : ds.map Turn.raw <+: raw
  written : out <+: replyPipe (ds.map Turn.body) ++ failure.bytes

variable {ed : Edition} {ds : List Turn}

private theorem validRead {xs : List Item} {seen : List Bytes} (ok : ValidBatch seen xs) :
    readItems (serialize xs) = some xs := by
  have parsed := validate_complete ok
  unfold validate at parsed
  split at parsed <;> try contradiction
  split at parsed <;> try contradiction
  cases parsed
  assumption

private theorem firstBatch {xs : List Item} {seen : List Bytes} {rest : Bytes}
    (ok : ValidBatch seen xs) (valid : ∀ d ∈ ds, Valid ed d)
    (eq : batchBytes xs ++ rest = replyPipe (ds.map Turn.body) ++ failure.bytes) :
    ∃ d more, ds = d :: more ∧ xs = d.answer.items ∧
      rest = replyPipe (more.map Turn.body) ++ failure.bytes := by
  cases ds with
  | nil =>
    simp [batchBytes,Frame.reply,Frame.bytes,Frame.header,replyPipe,JobChannel.HTTPS.failure] at eq
  | cons d more =>
    have frame {b : Bytes} (good : fits replyMax b.length) : (Frame.reply b).ok .reply :=
      decide_eq_true (Or.inl ⟨rfl,good⟩)
    have top := (decode_sound (valid d List.mem_cons_self).parsed).valid
    have wire : batchBytes xs ++ rest = (Frame.reply d.answer.body).bytes ++
        (replyPipe (more.map Turn.body) ++ failure.bytes) := by
      simpa only [replyPipe,List.map_cons,List.flatMap_cons,List.append_assoc,Turn.body] using eq
    obtain ⟨head,tail⟩ := encoding_unique (frame ok.2.2.2) (frame top.2.2.2) wire
    have same : serialize xs = serialize d.answer.items := congrArg Frame.body head
    have read := validRead ok
    rw [same,validRead top] at read
    exact ⟨d,more,rfl,(Option.some.inj read).symm,tail⟩

private theorem writes (cs : List Call) (os : List Output) :
    Circuit.commandsOf (written cs ++ os) = cs ++ Circuit.commandsOf os := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (c :: ·) ih

private theorem commandOrder {fuel : Nat} {hist : List Record} {net results : Bytes}
    {os : List Output} (auth : Authorized (owner ed) fuel hist net results os)
    (valid : ∀ d ∈ ds, Valid ed d)
    (eq : net = replyPipe (ds.map Turn.body) ++ failure.bytes) :
    Circuit.commandsOf os <+: ds.flatMap Turn.calls := by
  induction auth generalizing ds with
  | silent | last => exact List.nil_prefix
  | @interrupted fuel hist items rest results issued _ good _ sub =>
    obtain ⟨d,more,rfl,rfl,_⟩ := firstBatch good valid eq
    change Circuit.commandsOf (written issued) <+: commands d.answer.items ++ more.flatMap Turn.calls
    rw [← List.append_nil (written issued),writes]
    simpa only [show Circuit.commandsOf [] = [] by rfl,List.append_nil] using
      sub.trans (List.prefix_append _ (more.flatMap Turn.calls))
  | @round fuel hist records rest tail os _ good _ _ _ _ ih =>
    obtain ⟨d,more,rfl,items,eq'⟩ := firstBatch good valid eq
    obtain ⟨extra,later⟩ := ih (List.forall_mem_cons.mp valid).2 eq'
    change Circuit.commandsOf (written (commands (records.map Record.item)) ++ os) <+:
      commands d.answer.items ++ more.flatMap Turn.calls
    rw [writes,items]
    exact ⟨extra,by rw [List.append_assoc,later]⟩

theorem flattenPrefix {α β : Type} {xs ys : List α} (part : xs <+: ys) (f : α → List β) :
    xs.flatMap f <+: ys.flatMap f := by
  obtain ⟨tail,eq⟩ := part
  rw [← eq,List.flatMap_append]
  exact List.prefix_append _ _

variable {r : KernelRun} {k n : Nat} {raw : List Bytes}

theorem calls (frames : Pipes.Frames r k n) (emits : Core.Emits r k n (owner ed))
    (series : Series ed (Pipes.taken r k n .request) raw (Pipes.sent r k n .reply) ds) :
    Pipes.sent r k n .command <+: stream ((ds.flatMap Turn.calls).map Call.frame) ∧
    ∃ cs : List Call, cs <+: ds.flatMap Turn.calls ∧
      drain .command (Pipes.taken r k n .command).length (Pipes.taken r k n .command) =
        cs.map Call.frame ∧ (cs.map Call.id).Nodup := by
  let net := Pipes.sent r k n .reply
  let results := Pipes.sent r k n .result
  have issued : Circuit.commandsOf (agent (owner ed) net results).writes <+:
      ds.flatMap Turn.calls :=
    (List.IsPrefix.filterMap _ (controller_prefix (owner ed) series.written
      (List.prefix_refl results))).trans
      (commandOrder (core_guarantees (owner ed) _ results).1 series.valid rfl)
  constructor
  · have sent := emits.commands
    rw [planned,(Circuit.projected _).1] at sent
    exact sent.trans (flattenPrefix (issued.map Call.frame) Frame.bytes)
  have complete := visible ((frames.account .command).2.1.trans emits.commands)
    (Pipes.taken r k n .command).length
  rw [(Circuit.projected _).1] at complete
  obtain ⟨cs,sub,eq⟩ := List.prefix_map_iff.mp complete
  have unique := (core_guarantees (owner ed) net results).2.1
  rw [(Circuit.projected _).2] at unique
  exact ⟨cs,sub.trans issued,eq,unique.sublist (sub.map Call.id).sublist⟩

end Harness.Proofs.ProcessOrdering
