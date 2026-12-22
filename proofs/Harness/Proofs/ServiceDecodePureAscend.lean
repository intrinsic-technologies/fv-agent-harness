import Harness.Proofs.ServiceDecodePureClose
import Harness.Proofs.ServiceDecodeDocLeaf
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
variable {raw key xs tail : Bytes} {book book' : Archive} {i j a n k stop limit : Nat}
  {r : Kid} {f : Parent} {fs : List Parent} {ks : List Kid} {o : Atom.Output} {again : Resume}

theorem ClosedRow.ascendValid (p : ClosedRow raw book i fs r xs)
    (depth : fs.length < 64) (resume : Continuation raw (i+1) again) :
    Valid raw (ascend again i fs book r xs) := by
  induction fs generalizing book r xs with
  | nil =>
    rw [ascend]
    split
    · next done => exact p.root done
    · exact True.intro
  | cons f fs ih =>
    rw [List.length_cons] at depth
    rw [ascend]
    cases eq : ws xs with
    | nil => exact True.intro
    | cons b tail =>
      dsimp only
      split
      next comma =>
        rw [comma.1] at eq
        have wait := p.up
        rw [Prepared] at wait
        obtain ⟨g,prior,up⟩ := wait
        have more : r.stop < skip r.stop xs+1 := by have := ws_len xs; unfold skip; omega
        have attached := g.add p.tree p.row p.step p.lt more
        rw [p.next] at attached
        have family := prior.more (child := r) g.kind p.leaf p.lt p.pos eq
        exact resume depth (p.pos.punct eq (by decide) (by decide)) ⟨attached,family,up⟩
      next =>
        split
        next delim =>
          rw [delim] at eq
          exact ih (p.close depth eq) (by omega)
        next => exact True.intro

theorem installValid (resume : Continuation raw (i+1) again)
    (depth : fs.length < 64) (pos : Position raw j xs)
    (wait : Prepared raw book i j key fs) (ok : Atom.Sound xs o) :
    Valid raw (install again book i raw.length j fs key o) := by
  have post := (pos.atom ok).1
  unfold install
  split
  next yes =>
    split
    next room =>
      refine resume ?_ post ?_
      · exact room.1
      rw [Due]
      exact ⟨⟨Nat.lt_succ_self _,(ok.openCase yes).1,.empty,.nil,by simp,by simp⟩,
        Family.init pos ok yes,wait⟩
    next => exact True.intro
  next no =>
    obtain ⟨shape,leaf⟩ := ok.node pos (Bool.eq_false_iff.mpr no) i key depth
    have row := publishRow (fs := fs) (node := o.node raw.length i j key) (i := i)
      rfl post wait shape leaf (by simp [Atom.Output.node]) .empty
    exact row.ascendValid depth resume

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
