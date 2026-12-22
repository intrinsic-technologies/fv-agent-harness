import Harness.Spec.Channel.HTTPS.Progress

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false
namespace JobChannel.HTTPS.Disclosure

variable {cfg : Settings} {peer : Receipts} {xs ys : List Input}
  {s : Book} {u : Stage} {read written : Bytes}

structure Release (cfg : Settings) (peer : Receipts) (s : Book) (xs : List Input) : Prop where
  recipient : cfg.site = responses
  settings : Provider.Fixed cfg.cfg cfg.schema
  application : Session cfg peer s
  stream : Fits s xs
  bodies : xs.filterMap sent = s.log.map Post.body
  exact : ∀ i body, (xs.filterMap sent)[i]? = some body →
    ∃ p, s.log[i]? = some p ∧ p.body = body ∧ p.turn = i ∧
      p.site = responses ∧ p.runId = cfg.runId ∧ Accounted cfg peer s.log p
  whole : ((xs.filterMap sent).map List.length).sum ≤ allowance

theorem Fits.release (h : Fits s xs) (ok : Session cfg peer s)
    (site : cfg.site = responses) (fixed : Provider.Fixed cfg.cfg cfg.schema) :
    Release cfg peer s xs := by
  refine ⟨site,fixed,ok,h,(h.exact ok).1,?_,h.budget ok⟩
  intro i body mem
  obtain ⟨p,atIndex,msg,turn,dest,who,log⟩ := h.atIndex ok mem
  exact ⟨p,atIndex,msg,turn,dest.trans site,who,log⟩

theorem Consistent.release (h : Consistent cfg peer u read written xs)
    (site : cfg.site = responses) (fixed : Provider.Fixed cfg.cfg cfg.schema) :
    Release cfg peer u.book xs :=
  h.io.2.release h.valid site fixed

omit deployment in
private theorem snoc {a : Input} (h : xs <+: ys ++ [a]) :
    xs = ys ++ [a] ∨ xs <+: ys := by
  by_cases end_ : xs.length = (ys ++ [a]).length
  · exact .inl (h.eq_of_length end_)
  · have len : xs.length ≤ ys.length := by
      have := h.length_le
      simp only [List.length_append,List.length_cons,List.length_nil] at this end_
      omega
    exact .inr (List.prefix_iff_eq_take.mpr ((List.prefix_iff_eq_take.mp h).trans
      (List.take_append_of_le_length len)))

omit deployment in
private theorem issuedCut (ok : Session cfg peer s)
    (pre : ys <+: clear s none) :
    ∃ t, Session cfg peer t ∧ ys = clear t none ∧ t.log <+: s.log ∧
      t.replies <+: s.replies := by
  induction ok with
  | start =>
    have eq : ys = [] := List.eq_nil_of_prefix_nil pre
    exact ⟨_,.start,eq,List.prefix_rfl,List.prefix_rfl⟩
  | @send b rs body prior cond ih =>
    have add : clear (b.send rs (b.next cfg rs body)) none =
        clear b none ++ [.send body] := by
      simp [clear,Book.send,Book.next,final,cond.ready]
    rw [add] at pre
    rcases snoc pre with all | sub
    · exact ⟨_,.send prior cond,all.trans add.symm,List.prefix_rfl,List.prefix_rfl⟩
    · obtain ⟨t,p,h,log,replies⟩ := ih sub
      exact ⟨t,p,h,log.trans (List.prefix_append _ _),replies⟩
  | @accept b p raw a prior cond ih =>
    have add : clear (b.accept p raw a) none = clear b none ++ [.response raw] :=
      (Move.messages (.deliver (read := []) cond)).symm
    rw [add] at pre
    rcases snoc pre with all | sub
    · exact ⟨_,.accept prior cond,all.trans add.symm,List.prefix_rfl,List.prefix_rfl⟩
    · obtain ⟨t,p,h,log,replies⟩ := ih sub
      exact ⟨t,p,h,log,replies.trans (List.prefix_append _ _)⟩

omit deployment in
private theorem earlier {v : Option Bytes} (pre : ys <+: clear s v) :
    ys = clear s v ∨ ys <+: clear s none := by
  cases v with
  | none => exact .inr pre
  | some raw =>
    cases current : s.phase with
    | done | ready =>
      right
      simpa only [clear,current,final] using pre
    | reading p =>
      have end_ : clear s (some raw) = clear s none ++ [.response raw] := by
        simp [clear,current,final]
      rw [end_] at pre ⊢
      exact snoc pre

theorem Release.restrict (h : Release cfg peer s xs) (sub : ys <+: xs) :
    ∃ t, Release cfg peer t ys ∧ t.log <+: s.log ∧ t.replies <+: s.replies := by
  obtain ⟨last,eq⟩ := h.stream
  have pre : ys.filterMap asMessage <+: clear s last := by
    rw [← eq]
    obtain ⟨tail,rfl⟩ := sub
    rw [List.filterMap_append]
    exact List.prefix_append _ _
  rcases earlier pre with all | older
  · have fits : Fits s ys := ⟨last,all⟩
    exact ⟨s,fits.release h.application h.recipient h.settings,List.prefix_rfl,List.prefix_rfl⟩
  · obtain ⟨t,ok,w,log,replies⟩ := issuedCut h.application older
    have fits : Fits t ys := ⟨none,w⟩
    exact ⟨t,fits.release ok h.recipient h.settings,log,replies⟩

end JobChannel.HTTPS.Disclosure
