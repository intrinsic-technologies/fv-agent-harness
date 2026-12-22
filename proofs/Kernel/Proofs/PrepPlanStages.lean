import Kernel.Proofs.PrepPlanSegment

namespace Kernel.Proofs.Direct.PrepPlan
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.Execution
open Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {e : PlatformEnv} {h : Hardware} {sig : SignalSchedule}
variable {P Q R S : Predicate} {s t : GrubBoot.State} {k : Nat}

def Plan (e : PlatformEnv) (h : Hardware) (sig : SignalSchedule)
    (P : Predicate) (s : GrubBoot.State) (R : Predicate) : Prop :=
  ∀ k, s.index ≤ k →
    (∃ t, Segment e h sig P s.index s t.index t ∧ t.index ≤ k ∧ R t) ∨
    ∃ t, Segment e h sig P s.index s k t

namespace Plan

theorem here (safe : P s) (result : R s) : Plan e h sig P s R :=
  fun _ lo => .inl ⟨s,.zero rfl safe,lo,result⟩

theorem ofSegment (seg : Segment e h sig P s.index s t.index t) (result : R t) :
    Plan e h sig P s R := by
  intro k lo
  rcases Nat.le_total t.index k with hi | hi
  · exact .inl ⟨t,seg,hi,result⟩
  · obtain ⟨u,left,_⟩ := seg.split lo hi
    exact .inr ⟨u,left⟩

theorem step (safe : P s) (edge : Move e h (sig s.index) s t) (post : P t) (result : R t) :
    Plan e h sig P s R := by
  apply ofSegment (t := t) _ result
  rw [edge.index]
  exact .one rfl safe edge post

theorem bind (plan : Plan e h sig P s R) (next : ∀ {t}, R t → Plan e h sig P t S) :
    Plan e h sig P s S := by
  intro k lo
  rcases plan k lo with ⟨t,pre,hi,out⟩ | path
  · rcases next out k hi with ⟨u,tail,bound,done⟩ | ⟨u,tail⟩
    · exact .inl ⟨u,pre.trans tail,bound,done⟩
    · exact .inr ⟨u,pre.trans tail⟩
  · exact .inr path

theorem weaken (plan : Plan e h sig P s R) (f : ∀ {t}, R t → S t) :
    Plan e h sig P s S := by
  intro k lo
  rcases plan k lo with ⟨t,pre,hi,out⟩ | path
  · exact .inl ⟨t,pre,hi,f out⟩
  · exact .inr path

theorem history (plan : Plan e h sig P s R) :
    Plan e h sig P s (fun t => Segment e h sig P s.index s t.index t ∧ R t) := by
  intro k lo
  rcases plan k lo with ⟨t,pre,hi,out⟩ | path
  · exact .inl ⟨t,pre,hi,pre,out⟩
  · exact .inr path

theorem loop (I : Predicate) (start : I s)
    (body : ∀ {s}, I s → Plan e h sig P s (fun t => R t ∨ (s.index < t.index ∧ I t))) :
    Plan e h sig P s R := by
  intro k lo
  obtain ⟨fuel,bound⟩ : ∃ fuel, k < s.index + fuel := ⟨k+1,by omega⟩
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    rcases body start k lo with ⟨t,pre,hi,done | ⟨lt,next⟩⟩ | path
    · exact .inl ⟨t,pre,hi,done⟩
    · have left : k < t.index + fuel := by omega
      rcases ih next hi left with ⟨u,tail,last,out⟩ | ⟨u,tail⟩
      · exact .inl ⟨u,pre.trans tail,last,out⟩
      · exact .inr ⟨u,pre.trans tail⟩
    · exact .inr path

theorem poll (I : Predicate) (start : I s) (safe : ∀ {s}, I s → P s)
    (next : ∀ {s}, I s → R s ∨ ∃ t, Move e h (sig s.index) s t ∧ I t) :
    Plan e h sig P s R := by
  refine loop I start ?_
  intro s cur
  rcases next cur with done | ⟨t,edge,post⟩
  · exact here (safe cur) (.inl done)
  · exact step (safe cur) edge (safe post) (.inr ⟨by rw [edge.index]; exact Nat.lt_succ_self _,post⟩)

theorem inspect (plan : Plan e h sig P s R) (lo : s.index ≤ k) :
    (∃ t, Segment e h sig P s.index s t.index t ∧ t.index ≤ k ∧ R t) ∨
    ∃ t u, Segment e h sig P s.index s k t ∧ Move e h (sig k) t u ∧ P u := by
  have longer : (∃ t, Segment e h sig P s.index s t.index t ∧ t.index ≤ k ∧ R t) ∨
      ∃ t, Segment e h sig P s.index s (k+1) t := by
    rcases plan (k+1) (Nat.le_succ_of_le lo) with ⟨t,pre,hi,out⟩ | path
    · rcases Nat.lt_or_eq_of_le hi with lt | eq
      · exact .inl ⟨t,pre,Nat.le_of_lt_succ lt,out⟩
      · exact .inr ⟨t,eq ▸ pre⟩
    · exact .inr path
  rcases longer with done | ⟨t,path⟩
  · exact .inl done
  · obtain ⟨u,pre,edge⟩ := path.path.last lo
    exact .inr ⟨u,t,path.prefix pre (Nat.le_succ _),edge,path.finish⟩

theorem run (plan : Plan e h sig P s R) (closed : ∀ {t}, R t → terminal t = true)
    (n : Nat) : ∃ t, GrubBoot.run e h sig s n = some t ∧ P t ∧ (terminal t = true → R t) := by
  rcases plan.inspect (Nat.le_add_right s.index n) with ⟨t,seg,hi,out⟩ | ⟨t,u,seg,edge,_⟩
  · exact ⟨t,(run_iff rfl).mpr ⟨seg.path,hi,.inr (closed out)⟩,seg.finish,fun _ => out⟩
  · have actual := seg.path.run
    rw [Nat.add_sub_cancel_left] at actual
    exact ⟨t,actual,seg.finish,fun done => Bool.noConfusion (edge.active.symm.trans done)⟩

end Plan

theorem Segment.toPlan {i j : Nat} (seg : Segment e h sig P i s j t) (out : R t) :
    Plan e h sig P s R := by
  apply Plan.ofSegment _ out
  rw [seg.path.start,seg.path.finish]
  exact seg

end Kernel.Proofs.Direct.PrepPlan
