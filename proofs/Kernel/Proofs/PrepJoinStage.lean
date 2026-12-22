import Kernel.Proofs.PrepPlan

namespace Kernel.Proofs.Direct.PrepJoin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot
open PrepPlan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Stage (e : PlatformEnv) (h : Hardware) (P : Predicate)
    (s : GrubBoot.State) (R : Predicate) : Prop where
  scheduled : ∀ sig, PrepPlan.Plan e h sig P s R
  quiet : ∃ t, PrepPlan.Span e h noSignals s.index s t.index t ∧ R t

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}
variable {P R S : Predicate} {s : GrubBoot.State} {cpu : X86.State Ram}

namespace Stage

theorem here (safe : P s) (out : R s) : Stage e h P s R :=
  ⟨fun _ => .here safe out,s,.zero rfl,out⟩

theorem bind (first : Stage e h P s R) (next : ∀ {t}, R t → Stage e h P t S) :
    Stage e h P s S := by
  refine ⟨fun sig => (first.scheduled sig).bind fun result => (next result).scheduled sig,?_⟩
  obtain ⟨t,path,out⟩ := first.quiet
  obtain ⟨u,tail,last⟩ := (next out).quiet
  exact ⟨u,path.trans tail,last⟩

theorem weaken (stage : Stage e h P s R) (post : ∀ {t}, R t → S t) :
    Stage e h P s S := by
  obtain ⟨t,path,out⟩ := stage.quiet
  exact ⟨fun sig => (stage.scheduled sig).weaken post,t,path,post out⟩

theorem step (safe : P s) (next : ∀ a, ∃ t, Move e h a s t ∧ P t ∧ R t) :
    Stage e h P s R := by
  constructor
  · intro sig
    obtain ⟨t,move,post,out⟩ := next (sig s.index)
    exact .step safe move post out
  · obtain ⟨t,move,_,out⟩ := next none
    refine ⟨t,?_,out⟩
    rw [move.index]
    exact .one rfl move

theorem loop {A : Type} (I : A → Predicate) (rank : A → Nat) {a : A} (start : I a s)
    (body : ∀ {a s}, I a s →
      Stage e h P s (fun t => R t ∨ ∃ b, rank b < rank a ∧ I b t)) :
    Stage e h P s R := by
  suffices ∀ n, ∀ {a s}, rank a = n → I a s → Stage e h P s R from this _ rfl start
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a s eq cur
    refine ⟨?_,?_⟩
    · intro sig
      apply ((body cur).scheduled sig).history.bind
      rintro t ⟨seg,out | ⟨b,lt,next⟩⟩
      · exact .here seg.finish out
      · exact (ih (rank b) (by rw [← eq]; exact lt) rfl next).scheduled sig
    · obtain ⟨t,path,out | ⟨b,lt,next⟩⟩ := (body cur).quiet
      · exact ⟨t,path,out⟩
      · obtain ⟨u,tail,done⟩ := (ih (rank b) (by rw [← eq]; exact lt) rfl next).quiet
        exact ⟨u,path.trans tail,done⟩

theorem interruptible (I : Predicate) (start : I s) (safe : ∀ {s}, I s → P s)
    (ordinary : ∀ {s}, I s → ∀ a, (raiseCpuSignal a s.cpu).Current_Event ≠ .NMI_Event →
      ∃ t, Move e h a s t ∧ P t ∧ R t)
    (interrupt : ∀ {s}, I s → ∀ a b, (raiseCpuSignal a s.cpu).Current_Event = .NMI_Event →
      ∃ t u, Move e h a s t ∧ P t ∧ Move e h b t u ∧ I u ∧
        (b = none → u.cpu.Current_Event ≠ .NMI_Event)) :
    Stage e h P s R := by
  constructor
  · intro sig
    refine PrepPlan.Plan.loop I start ?_
    intro v cur
    by_cases nmi : (raiseCpuSignal (sig v.index) v.cpu).Current_Event = .NMI_Event
    · obtain ⟨t,u,enter,ok,leave,post,_⟩ :=
        interrupt cur (sig v.index) (sig (v.index + 1)) nmi
      have first : Segment e h sig P v.index v (v.index + 1) t :=
        .one rfl (safe cur) enter ok
      have both := first.snoc leave (safe post)
      exact both.toPlan (.inr ⟨by rw [leave.index,enter.index]; omega,post⟩)
    · obtain ⟨t,edge,ok,out⟩ := ordinary cur (sig v.index) nmi
      exact .step (safe cur) edge ok (.inl out)
  · by_cases nmi : s.cpu.Current_Event = .NMI_Event
    · obtain ⟨t,u,enter,_,leave,post,clear⟩ := interrupt start none none nmi
      obtain ⟨v,edge,_,out⟩ := ordinary post none (clear rfl)
      refine ⟨v,?_,out⟩
      rw [edge.index,leave.index,enter.index]
      exact .snoc (.snoc (.one rfl enter) leave) edge
    · obtain ⟨t,edge,_,out⟩ := ordinary start none nmi
      refine ⟨t,?_,out⟩
      rw [edge.index]
      exact .one rfl edge

variable [Kernel.Proofs.NetworkConfig]

theorem stages (whole : Stage e h (Safe w l cpu.external) (initial cpu)
    (fun t => Outcome w e l h cpu.external t ∧
      (t.cpu.RIP = KernelLinkMap.pinned.faultHaltPc → ¬ h.Supported))) :
    Stages w e l h cpu := by
  obtain ⟨t,path,out,reject⟩ := whole.quiet
  exact ⟨fun sig => (whole.scheduled sig).weaken (fun result => result.1),
    t,path,out.terminal,reject⟩

end Stage

end Kernel.Proofs.Direct.PrepJoin
