import Harness.Proofs.HighCloseSpec
import Harness.Proofs.HighClosePop

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing
open Transport (CertWalk SafeReturn)
open Doc
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j : Nat} {xs : Bytes}

variable [Separate σ]

variable {book : Archive} {fs : List Doc.Parent} {key raw : Bytes}
  {r : Kid} {again : Doc.Resume} {o : Doc.Atom.Output}

theorem postLeaf (p : Doc.Position raw j xs) (ok : Doc.Atom.Sound xs o)
    (no : o.descend = false) (q : Doc.Atom.Finish s t u raw.length i j fs.length o)
    (wait : Doc.Waiting s raw u.external book i j key fs) :
    let node := o.node raw.length i j key
    ∃ v, PostedChild s v raw (book.record node) i fs node.toKid o.rest ∧ CertWalk u v := by
  have pc := q.toBase
  rw [Doc.Atom.pcFor,no,ite_eq_right (by decide)] at pc
  obtain ⟨v,pv,walk⟩ := finish pc q.idx
  obtain ⟨shape,leaf⟩ := ok.node p no i key q.more
  exact ⟨v,publish (node := o.node raw.length i j key) pv rfl (p.atom ok).1 wait q.data
    shape leaf (Kids.empty ..) (Forest.empty ..),walk⟩

variable [StackModel σ]

theorem root (exit : HighEpilogue) (p : PostedChild s t raw book i [] r xs)
    (params : Doc.Params s raw) (again : Doc.Resume)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    Checked.Completed s raw (ascend again i [] book r xs) := by
  have finalStep := Closing.done exit params.constants p.closed safe walk
  rw [ascend]
  unfold DoneResult at finalStep
  split
  next done =>
    rw [ite_eq_left done] at finalStep
    obtain ⟨u,q,diff,cert⟩ := finalStep
    have := q.args.depth
    have := q.args.localNat 88 (by decide)
    have reset := keepCleared p.closed.fixed.reset diff (by unfold Moved Doc.pos SpanAt; intros; omega)
    have h := p.wait
    rw [Doc.Waiting] at h
    obtain ⟨first,_,head⟩ := h
    have value := p.leaf.document p.pos head done
    have tree : book.tree 1 = r.value := by
      rw [Archive.tree,← first]
      exact congrArg Kid.value p.row
    have top := p.closed.high
    have lo := p.closed.low
    have next := p.next
    have := p.closed.cursor.fit
    have safe := Doc.Keep.moved q.args r.next r.stop 0 (by omega) (by omega)
    have forest := p.forest.move (book' := book) (by omega) (by omega) diff
      (fun k h => safe.off k (by unfold Doc.Protected at h ⊢; omega))
      (Nat.le_refl _) (fun _ _ _ => rfl)
    rw [first,next] at forest
    exact ⟨u,q,reset,forest.complete (by omega) (by omega) (by omega)
      (q.sentinel params.sentinel),by rw [tree]; exact value,cert⟩
  next extra =>
    rw [ite_eq_right extra] at finalStep
    exact finalStep

theorem ascend_run (exit : HighEpilogue) (params : Doc.Params s raw) (resume : Checked.Continues s raw (i+1) again)
    (p : PostedChild s t raw book i fs r xs)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    Checked.Completed s raw (ascend again i fs book r xs) := by
  induction fs generalizing t book r xs with
  | nil => exact root exit p params again safe walk
  | cons f fs ih =>
    have wait := p.wait
    rw [Doc.Waiting] at wait
    have h := wait.1
    have lt : f.index < i := by have := h.lt; have := p.step; have := p.next; omega
    have pop := Closing.pop exit params.constants p.closed h.top h.low lt h.data.tag h.kind safe walk
    unfold PopResult at pop
    rw [ascend]
    cases eq : ws xs with
    | nil => rw [eq] at pop; exact pop
    | cons b tail =>
      rw [eq] at pop
      dsimp only at pop ⊢
      split
      next comma =>
        rw [ite_eq_left comma] at pop
        obtain ⟨u,pu,diff,cert⟩ := pop
        rw [comma.1] at eq
        exact resume pu (p.pos.punct eq (by decide) (by decide)) (p.comma eq pu diff) cert
      next no =>
        rw [ite_eq_right no] at pop
        split
        next delim =>
          rw [ite_eq_left delim] at pop
          obtain ⟨u,pu,cert⟩ := pop
          rw [delim] at eq
          exact ih (p.pop eq pu) cert
        next bad =>
          rw [ite_eq_right bad] at pop
          exact pop

theorem install_run (exit : HighEpilogue) (params : Doc.Params s raw) (resume : Checked.Continues s raw (i+1) again)
    (pos : Doc.Position raw j xs) (q : Doc.Atom.Finish s t u raw.length i j fs.length o)
    (ok : Doc.Atom.Sound xs o) (wait : Doc.Waiting s raw t.external book i j key fs)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s u) :
    Checked.Completed s raw (install again book i raw.length j fs key o) := by
  have fit : j ≤ 4194304 := by have := pos.len; have := params.input.bound; omega
  have keep := Doc.Keep.atom q.args q.high fit fs.length
  have live := wait.move (book' := book) q.args q.high fit q.more q.diff keep (fun _ _ => rfl)
  unfold install
  split
  next yes =>
    have pc := q.toBase
    rw [Doc.Atom.pcFor,ite_eq_left yes] at pc
    have push := Closing.push exit pc safe walk
    unfold PushResult at push
    split
    next room =>
      rw [ite_eq_left room] at push
      obtain ⟨v,pv,diff,slot,cert⟩ := push
      exact resume pv (pos.atom ok).1 (afterPush pos ok yes q live diff slot) cert
    next full =>
      rw [ite_eq_right full] at push
      exact push
  next no =>
    obtain ⟨v,pv,cert⟩ := Closing.postLeaf pos ok (Bool.eq_false_iff.mpr no) q live
    exact Closing.ascend_run exit params resume pv safe (walk.join cert)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked

theorem highClose (exit : HighEpilogue) : HighClose := by
  intro σ _ _ _ _ _ _ _ _ s t u raw xs key book i j fs again o
  intro params resume pos q ok wait safe walk
  exact Closing.install_run exit params resume pos q ok wait safe walk

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
