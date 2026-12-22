import Harness.Spec.Channel.HTTPS.Ledger
import Harness.Spec.Channel.Harness.Circuit

set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness

def failure : Frame := ⟨0x12,[]⟩

def supply (ds : List Delivery) :=
  replyPipe (ds.map fun d => d.answer.body) ++ failure.bytes

def offered (ds : List Delivery) :=
  ds.flatMap fun d => commands d.answer.items

private theorem reread {xs : List Item} {seen : List Bytes} (h : ValidBatch seen xs) :
    readItems (serialize xs) = some xs := by
  have v := validate_complete h
  unfold validate at v
  split at v <;> try contradiction
  split at v <;> try contradiction
  cases v
  assumption

private theorem peel {xs : List Item} {rest : Bytes} {priorIds : List Bytes}
    {ds : List Delivery} (good : ValidBatch priorIds xs)
    (valid : ∀ d ∈ ds, ValidBatch [] d.answer.items)
    (eq : batchBytes xs ++ rest = supply ds) :
    ∃ d more, ds = d :: more ∧ xs = d.answer.items ∧ rest = supply more := by
  cases ds with
  | nil => simp [batchBytes,Frame.reply,Frame.bytes,Frame.header,supply,replyPipe,failure] at eq
  | cons d ds =>
    have hdr (x : Bytes) (h : fits replyMax x.length) : (Frame.reply x).ok .reply := by
      simp only [Frame.ok,Frame.reply,Pipe.accepts]
      exact decide_eq_true (Or.inl ⟨trivial,h⟩)
    have top := valid d List.mem_cons_self
    have e : batchBytes xs ++ rest = (Frame.reply d.answer.body).bytes ++ supply ds := by
      simpa only [supply,replyPipe,List.map_cons,List.flatMap_cons,List.append_assoc] using eq
    obtain ⟨frame,tail⟩ := encoding_unique (hdr _ good.2.2.2) (hdr _ top.2.2.2) e
    have same : serialize xs = serialize d.answer.items := congrArg Frame.body frame
    have read := reread good
    rw [same,reread top] at read
    exact ⟨d,ds,rfl,(Option.some.inj read).symm,tail⟩

private theorem written_calls (xs : List Call) (os : List Output) :
    Circuit.commandsOf (written xs ++ os) = xs ++ Circuit.commandsOf os := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

private theorem order {cfg : Config} {n : Nat} {h : List Record} {net results : Bytes}
    {out : List Output} (auth : Authorized cfg n h net results out) {ds : List Delivery}
    (valid : ∀ d ∈ ds, ValidBatch [] d.answer.items) (eq : net = supply ds) :
    Circuit.commandsOf out <+: offered ds := by
  induction auth generalizing ds with
  | silent | last => exact List.nil_prefix
  | @interrupted fuel hist items rest bytes issued _ good _ sub =>
    obtain ⟨d,more,rfl,rfl,_⟩ := peel good valid eq
    change Circuit.commandsOf (written issued) <+: commands d.answer.items ++ offered more
    rw [← List.append_nil (written issued),written_calls]
    simpa only [show Circuit.commandsOf [] = [] by rfl,List.append_nil] using
      sub.trans (List.prefix_append _ (offered more))
  | @round fuel hist records rest tail out _ good _ _ _ _ ih =>
    obtain ⟨d,more,rfl,items,eq'⟩ := peel good valid eq
    obtain ⟨extra,later⟩ := ih (List.forall_mem_cons.mp valid).2 eq'
    change Circuit.commandsOf (written (commands (records.map Record.item)) ++ out) <+:
      commands d.answer.items ++ offered more
    rw [written_calls,items]
    exact ⟨extra,by rw [List.append_assoc,later]⟩

variable {j : Settings} {reply : Receipts} {s : Book} {raw results : Bytes}

theorem Session.issued (ok : Session j reply s) (read : raw <+: supply s.replies)
    (results : Bytes) :
    Circuit.commandsOf (agent j.cfg raw results).writes <+: offered s.replies := by
  have extended := controller_prefix j.cfg read (List.prefix_refl results)
  exact (List.IsPrefix.filterMap _ extended).trans
    (order (core_guarantees j.cfg _ results).1 (fun _ h => (ok.accepted _ h).2.valid) rfl)

def Origin (j : Settings) (reply : Receipts) (s : Book) (c : Call) : Prop :=
  ∃ d ∈ s.replies, Accounted j reply s.log d.post ∧ reply d.post d.raw ∧
    Accepted j.cfg.model d.raw d.answer ∧
    ∃ fields, Provider.Value.obj fields ∈ d.answer.output ∧ Provider.Names fields c

theorem Session.origin (ok : Session j reply s) {c : Call} (mem : c ∈ offered s.replies) :
    Origin j reply s c := by
  obtain ⟨d,prior,member⟩ := List.mem_flatMap.mp mem
  obtain ⟨post,auth,checked⟩ := ok.delivered prior
  exact ⟨d,prior,post,auth,checked,
    checked.origin ⟨_,_,checked.valid,rfl,member⟩⟩

theorem Session.offeredOnce (ok : Session j reply s) :
    ((offered s.replies).map Call.id).Nodup := by
  simpa only [offered,List.map_flatMap,ids,callIds,Function.comp_def] using ok.singleUse.2.2

end JobChannel.HTTPS
