import Harness.Spec.Channel.HTTPS.Effects

set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness Provider

variable {j : Settings} {reply : Receipts} {s : Book} {raw results cmds : Bytes}

structure ServiceIO (s : Book) (controllerIn serviceOut : Bytes) : Prop where
  input : requests s <+: controllerIn
  output : serviceOut <+: supply s.replies

structure CoreIO (cfg : Config) (raw results req cmds : Bytes) : Prop where
  requests : req <+: planned cfg raw results .request
  commands : cmds <+: planned cfg raw results .command

def submitted (s : Book) := s.log.map fun p => Frame.request p.query

private theorem drain_stream {dir : Pipe} {fs : List Frame} (ok : ∀ f ∈ fs, f.ok dir) :
    drain dir fs.length (stream fs) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    change drain dir (fs.length+1) (f.bytes ++ stream fs) = _
    rw [drain,parse_encoded first]
    exact congrArg (f :: ·) (ih rest)

theorem Session.frames (ok : Session j reply s) :
    drain .request (submitted s).length (requests s) = submitted s := by
  have eq : requests s = stream (submitted s) := by
    simp only [submitted,requests,stream,List.flatMap_map]
  rw [eq]
  apply drain_stream
  intro f mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact decide_eq_true (And.intro rfl (ok.sent _ hp).fixed.2.2.1)

def Matching (j : Settings) (reply : Receipts) (s : Book) (raw results : Bytes) :=
  submitted s <+: expected .request (agent j.cfg raw results).writes ∧
  ∀ d ∈ s.replies, (submitted s)[d.post.turn]? = some (Frame.request d.post.query) ∧
    Accounted j reply s.log d.post ∧ reply d.post d.raw ∧
    Accepted j.cfg.model d.raw d.answer

theorem Accounted.atTurn {p : Post} (ok : Accounted j reply s.log p) :
    (submitted s)[p.turn]? = some (Frame.request p.query) := by
  obtain ⟨old,rs,_,⟨extra,eq⟩,_,found⟩ := ok
  have index : p.turn = old.log.length := (congrArg Post.turn found).symm
  rw [submitted,index,← eq,List.getElem?_map,List.append_assoc,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem Session.matched (ok : Session j reply s) (issued : requests s <+:
    planned j.cfg raw results .request) : Matching j reply s raw results := by
  have h := visible issued (submitted s).length
  rw [ok.frames] at h
  exact ⟨h,fun d m => ⟨(ok.delivered m).1.atTurn,ok.delivered m⟩⟩

structure Assurance (j : Settings) (reply : Receipts) (s : Book)
    (raw results cmds : Bytes) : Prop where
  sent : ∀ p ∈ s.log, Accounted j reply s.log p
  matched : Matching j reply s raw results
  budget : charged s.log ≤ allowance
  ordered : s.log.map Post.turn = List.range s.log.length ∧
    (s.replies.map fun d => d.post.turn) = List.range s.replies.length
  fresh : (callIds s).Nodup
  received : raw <+: supply s.replies
  commands : Circuit.commandsOf (agent j.cfg raw results).writes <+: offered s.replies
  commandBytes : cmds <+: planned j.cfg raw results .command
  localEffects : ∀ initial scenario k n,
    Local j reply s initial scenario (drain .command k cmds) n

theorem compose {readReq sentReq sentReply : Bytes} (ok : Session j reply s)
    (service : ServiceIO s readReq sentReply)
    (requestFIFO : readReq <+: sentReq) (replyFIFO : raw <+: sentReply)
    (core : CoreIO j.cfg raw results sentReq cmds) : Assurance j reply s raw results cmds := by
  have read := replyFIFO.trans service.output
  exact ⟨ok.sent,ok.matched (service.input.trans (requestFIFO.trans core.requests)),ok.budget.2,
    ⟨ok.budget.1,ok.ordered⟩,ok.singleUse.2.2,read,ok.issued read results,core.commands,
    ok.localEffects read core.commands⟩

end JobChannel.HTTPS
