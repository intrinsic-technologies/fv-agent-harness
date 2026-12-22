import Harness.Proofs.Guarantees.ReplyHistoryParsed
import Harness.Proofs.Guarantees.ReplyHistoryPost

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Kernel.Spec.Machine
open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Http.Cpu (PositiveReads AllBlocksUsed)

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j k l d : Nat} {pass : Bool}
  {ps qs xs ys : List Bytes} {raw : Bytes} {x : TlsExchange}

theorem LastRead.weaken (h : LastRead r i j pass) (lo : k ≤ i)
    (hi : j ≤ l) (tail : Quiet r j l) : LastRead r k l pass := by
  obtain ⟨a,b,mask,c,before,after,read,quiet,result⟩ := h
  exact ⟨a,b,mask,c,by omega,by omega,read,quiet.join tail,result⟩

private theorem still : Quiet r i i := fun _ lo hi => by omega

private def Ended (r : KernelRun) (i j : Nat) (ps xs : List Bytes) : Prop :=
  (ps = [] ∧ xs = [] ∧ Quiet r i j) ∨
  (ps ≠ [] ∧ xs = ps ∧ LastRead r i j true) ∨
  ∃ pre, ps = pre ++ [[]] ∧ (xs = pre ∨ LastRead r i j false)

private theorem Ended.same (left : Ended r i j ps xs) (clean : [] ∉ ps) :
    xs = ps := by
  rcases left with ⟨hp,hx,_⟩ | ⟨_,eq,_⟩ | ⟨pre,hp,_⟩
  · exact hx.trans hp.symm
  · exact eq
  · exact False.elim (clean (by rw [hp]; simp))

private theorem Ended.extend (left : Ended r i j ps xs)
    (le : j ≤ l) (gap : Quiet r j l) : Ended r i l ps xs := by
  rcases left with ⟨hp,hx,quiet⟩ | ⟨hp,eq,h⟩ | ⟨pre,hp,eq | h⟩
  · exact .inl ⟨hp,hx,quiet.join gap⟩
  · exact .inr (.inl ⟨hp,eq,h.weaken (Nat.le_refl _) le gap⟩)
  · exact .inr (.inr ⟨pre,hp,.inl eq⟩)
  · exact .inr (.inr ⟨pre,hp,.inr (h.weaken (Nat.le_refl _) le gap)⟩)

private theorem Ended.join (left : Ended r i j ps xs) (right : Ended r j l qs ys)
    (lo : i ≤ j) (hi : j ≤ l) (ok : [] ∉ ps ∨ qs = []) :
    Ended r i l (ps ++ qs) (xs ++ ys) := by
  rcases right with ⟨hq,hy,quiet⟩ | ⟨hq,eq,h⟩ | ⟨pre,hq,more⟩
  · rw [hq,hy,List.append_nil,List.append_nil]
    exact left.extend hi quiet
  · have same := left.same (ok.resolve_right hq)
    exact .inr (.inl ⟨by simp [hq],by rw [same,eq],h.weaken lo (Nat.le_refl _) still⟩)
  · have same := left.same (ok.resolve_right (by rw [hq]; simp))
    refine .inr (.inr ⟨ps ++ pre,by rw [hq,List.append_assoc],?_⟩)
    rcases more with eq | h
    · exact .inl (by rw [same,eq])
    · exact .inr (h.weaken lo (Nat.le_refl _) still)

private theorem Joined.summary (h : Joined r i j ps xs) :
    i ≤ j ∧ PositiveReads xs ∧ Ended r i j ps xs := by
  induction h with
  | quiet le gap => exact ⟨le,by simp [PositiveReads],.inl ⟨rfl,rfl,gap⟩⟩
  | failed le => exact ⟨le,by simp [PositiveReads],.inr (.inr ⟨[],rfl,.inl rfl⟩)⟩
  | @checked i j a b mask c raw lo read stop size =>
    subst j
    have ab := read.before
    have bt := read.tested
    have tc := read.returned
    refine ⟨by omega,by simpa [PositiveReads] using size,?_⟩
    cases time : timely r b with
    | true =>
      refine .inr (.inl ⟨by simp,rfl,a,b,mask,c,lo,by omega,read,still,?_⟩)
      rw [read.copy,read.result,time]
      exact read.count.1
    | false =>
      refine .inr (.inr ⟨[],rfl,.inr ⟨a,b,mask,c,lo,by omega,read,still,?_⟩⟩)
      rw [read.copy,read.result,time]
      exact (by decide : (0xffffffff : BitVec 32).toInt ≤ 0)
  | join _ _ ok ih next =>
    refine ⟨Nat.le_trans ih.1 next.1,?_,ih.2.2.join next.2.2 ih.1 next.1 ok⟩
    intro b mem
    rcases List.mem_append.mp mem with first | second
    · exact ih.2.1 b first
    · exact next.2.1 b second

theorem Joined.same (h : Joined r i j ps xs) (clean : [] ∉ ps) : xs = ps :=
  h.summary.2.2.same clean

theorem Parsed.outcome
    (failed : ∀ pre : List Bytes, AllBlocksUsed (pre ++ [[]]) →
      Http.response (pre ++ [[]]) = [] ∧ Http.response pre = [])
    (h : Parsed r x d raw) : PostOutcome r x d raw := by
  obtain ⟨i,j,ps,lo,hi,trace,used,eq,tail⟩ := h.parse
  obtain ⟨le,valid,last⟩ := trace.summary
  have quiet : Quiet r j d := by
    intro u lower upper
    have silent := tail u lower (by omega)
    exact ⟨silent.read,silent.post⟩
  refine ⟨by omega,h.post,h.single,valid,?_,?_⟩
  · intro good
    refine ⟨fun zero => good (h.status.mp zero),?_⟩
    rcases last with ⟨empty,_,_⟩ | ⟨_,same,read⟩ | ⟨pre,shape,_⟩
    · rw [empty] at eq
      exact False.elim (good (eq.trans (show Http.response [] = [] from rfl)))
    · rw [← same] at used eq
      exact ⟨eq,used,read.weaken lo hi quiet⟩
    · rw [shape] at used eq
      exact False.elim (good (eq.trans (failed pre used).1))
  · intro bad
    refine ⟨h.status.mpr bad,?_⟩
    rcases last with ⟨_,empty,_⟩ | ⟨_,same,_⟩ | ⟨pre,shape,same | read⟩
    · exact .inl (by simpa only [empty] using (show Http.response [] = [] from rfl))
    · exact .inl (by rw [same,← eq,bad])
    · rw [shape] at used
      exact .inl (by rw [same]; exact (failed pre used).2)
    · exact .inr (read.weaken lo hi quiet)

end Harness.Proofs.ReplyHistory
