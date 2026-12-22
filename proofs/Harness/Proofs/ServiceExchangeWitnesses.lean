import Harness.Proofs.ServiceRequestConsumption
import Harness.Spec.Channel.HTTPS.Origin

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent
open Harness.Spec.Runtime
open Pipes (sent taken read written Frames)
open Disclosure hiding sent
open _root_.JobChannel.Harness

def Issued (cfg : Settings) (before : Stage) (op : AppInput)
    (seen : Bytes) (p : Post) : Prop :=
  ∃ rs, before = .active before.book ∧ op = .send p.body ∧
    p = before.book.next cfg rs p.body ∧ Permit cfg before.book rs p.body ∧
    Next (requests before.book) (Frame.request p.query).bytes seen

def Answered (cfg : Settings) (peer : Receipts) (before : Stage) (op : AppInput)
    (d : Delivery) : Prop :=
  before = .active before.book ∧ op = .response d.raw ∧
    Return cfg peer before.book d.post d.raw d.answer

private theorem changes {cfg : Settings} {peer : Receipts} {seen : Bytes}
    {u v : Stage} {op : AppInput} (step : Move cfg peer seen u op v) :
    (∀ p ∈ v.book.log, p ∈ u.book.log ∨ Issued cfg u op seen p) ∧
    (∀ d ∈ v.book.replies, d ∈ u.book.replies ∨ Answered cfg peer u op d) := by
  cases step with
  | tick | close | reject => exact ⟨fun _ m => .inl m,fun _ m => .inl m⟩
  | submit permit seen =>
    refine ⟨fun p m => ?_,fun _ m => .inl m⟩
    rcases List.mem_append.mp m with found | last
    · exact .inl found
    · obtain rfl := List.mem_singleton.mp last
      exact .inr ⟨_,rfl,rfl,rfl,permit,seen⟩
  | deliver accept =>
    refine ⟨fun _ m => .inl m,fun d m => ?_⟩
    rcases List.mem_append.mp m with found | last
    · exact .inl found
    · obtain rfl := List.mem_singleton.mp last
      exact .inr ⟨rfl,rfl,accept⟩

variable {r : KernelRun} {k n i : Nat} {s : Service} {out : NicResult}
variable {p : Post} {reply : Delivery} {server : ProviderLog}

theorem Follows.times (h : Follows r k n s) :
    (∀ p ∈ (s.book n).log, ∃ i < n,
      Issued s.settings (s.stage i) (s.event i) (taken r k i .request) p) ∧
    (∀ d ∈ (s.book n).replies, ∃ i < n,
      Answered s.settings s.receipts (s.stage i) (s.event i) d) := by
  induction n with
  | zero =>
    rw [Service.book,h.start,beginAt]
    split <;> exact ⟨(fun _ m => nomatch m), fun _ m => nomatch m⟩
  | succ n ih =>
    obtain ⟨oldP,oldD⟩ := ih (h.cut (Nat.le_succ n))
    obtain ⟨post,answer⟩ := changes (h.event n (Nat.lt_succ_self _))
    constructor
    · intro p mem
      rcases post p mem with past | now
      · obtain ⟨i,lt,step⟩ := oldP _ past
        exact ⟨i,by omega,step⟩
      · exact ⟨n,Nat.lt_succ_self _,now⟩
    · intro d mem
      rcases answer d mem with past | now
      · obtain ⟨i,lt,step⟩ := oldD _ past
        exact ⟨i,by omega,step⟩
      · exact ⟨n,Nat.lt_succ_self _,now⟩

theorem Follows.disabled (h : Follows r k n s) (no : (Page.launch r k).1 = none) :
    s.stage n = Agent.disabled := by
  induction n with
  | zero => rw [h.start,beginAt,no]; rfl
  | succ n ih =>
    have step := h.event _ (Nat.lt_succ_self _)
    rw [ih (h.cut (Nat.le_succ n)),Agent.disabled] at step
    exact step.endOnce.1

theorem Follows.issued (h : Follows r k n s) (mem : p ∈ (s.book n).log) :
    ∃ i < n, s.event i = .send p.body ∧ p.turn = (s.book i).log.length ∧
      (requests (s.book i) ++ (Frame.request p.query).bytes) <+: taken r k i .request ∧
      Issued s.settings (s.stage i) (s.event i) (taken r k i .request) p := by
  obtain ⟨t,lt,order⟩ := h.times.1 p mem
  have sub := (h.cut (Nat.le_of_lt lt)).consistent.inputs
  refine ⟨t,lt,?_,?_,?_,order⟩
  · exact order.choose_spec.2.1
  · exact congrArg Post.turn order.choose_spec.2.2.1
  · exact order.choose_spec.2.2.2.2.grow sub

theorem Follows.acceptance (h : Follows r k n s) (tls : Authenticated s.receipts server)
    (mem : reply ∈ (s.book n).replies) :
    ∃ i j, i < j ∧ j < n ∧ s.event i = .send reply.post.body ∧
      s.event j = .response reply.raw ∧
      (requests (s.book i) ++ (Frame.request reply.post.query).bytes) <+: taken r k i .request ∧
      server responses s.settings.runId reply.post.turn reply.post.body reply.raw ∧
      Accepted s.settings.cfg.model reply.raw reply.answer := by
  obtain ⟨j,lt,_,arrived,ret⟩ := h.times.2 _ mem
  have early := h.cut (Nat.le_of_lt lt)
  have listed : reply.post ∈ (s.book j).log := by
    have eq := early.consistent.valid.aligned
    rw [Service.book,← eq,ret.reading]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨i,before,send,_,prev,_⟩ := early.issued listed
  obtain ⟨site,id,_⟩ := (early.consistent.valid.sent _ listed).fixed
  refine ⟨i,j,before,lt,send,arrived,prev,?_,decode_sound ret.parsed⟩
  rw [← h.site,← site,← id]
  exact tls _ _ ret.channel

end JobChannel.HTTPS.Agent
