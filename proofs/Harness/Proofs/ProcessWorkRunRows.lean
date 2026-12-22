import Harness.Proofs.ProcessWorkRunReceipts
import Harness.Proofs.ProcessWorkRunChildSpec
import Harness.Proofs.ProcessWorkRunBody

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessWorkRun
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent JobChannel.Harness

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n i j h d : Nat} {p : Fin 16}
    {a : Tools.Action} {f : Frame}

structure ParentCalls (r : KernelRun) (k n : Nat) : Prop where
  noExec : ∀ j, k ≤ j → j < k+n → Call Spec.Runtime.large r.state 1 j →
    (r.state j).cpu.GPR[0] ≠ 23
  files : ∀ i f a, (frames r k n)[i]? = some f → Tools.prepare f = some a → a.tool = .run →
    ∀ j, (j,1) ∈ rows r k n (i+1) → ForkAt r k i f a j ∧
      ∀ l, (l,1) ∈ rows r k n (i+1) → j = l

private theorem atForkRow (proof : ProcessTools.RunProof Observed r k n)
    (frame : (frames r k n)[i]? = some f) (prepared : Tools.prepare f = some a)
    (tool : a.tool = .run) (member : (j,1) ∈ rows r k n (i+1)) :
    ForkAt r k i f a j ∧ ∃ first : ResultIO.Event, first.nr r = 27 ∧
      ProcessResults.Past r k j i f [first] := by
  obtain ⟨file,ranked⟩ := List.mem_filter.mp member
  obtain ⟨lo,hi,call,_,number⟩ := mem_fileCalls.mp file
  have pos : rank r k (j,1) = i+1 := eq_of_beq ranked
  obtain ⟨s,es,t,record⟩ := proof.atRank lo hi call number pos frame prepared tool
  have num := record.facts.file number
  obtain ⟨first,rfl,seen⟩ := record.facts.fork num
  exact ⟨⟨lo,record.accepted,tool,call,BitVec.eq_of_toNat_eq num⟩,
    first,seen.paired.pipe.1,record.past⟩

private theorem noPriorFork (fork : ForkAt r k i f a j)
    (past : ∃ first : ResultIO.Event, first.nr r = 27 ∧ ProcessResults.Past r k h i f [first]) :
    ¬ j < h := by
  intro lt
  obtain ⟨first,num,record⟩ := past
  obtain ⟨e,mem,eq⟩ := record.calls.2.2 j ⟨fork.low,lt,fork.accepted.1,fork.call⟩
  obtain rfl := List.mem_singleton.mp mem
  rw [ResultIO.Event.nr,eq,fork.nr] at num
  exact (by decide : ¬ (22 : BitVec 64).toNat = 27) num

theorem parentCalls (classes : ProcessTools.ParentClasses r k n)
    (proof : ProcessTools.RunProof Observed r k n) : ParentCalls r k n := by
  constructor
  · intro j lo hi call exec
    apply (classes j lo hi call).noRebinding
    rw [nr,exec]
    decide
  intro i f a frame prepared tool j member
  obtain ⟨one,left⟩ := atForkRow proof frame prepared tool member
  refine ⟨one,?_⟩
  intro h other
  obtain ⟨two,right⟩ := atForkRow proof frame prepared tool other
  exact Nat.le_antisymm (Nat.le_of_not_lt (noPriorFork two left))
    (Nat.le_of_not_lt (noPriorFork one right))

structure Children (r : KernelRun) (k n : Nat) : Prop where
  net : ∀ j p, k ≤ j → j < k+n → Transport.entered Spec.Runtime.large r.state j p →
    ToolsImage r k j p → 3 ≤ p.val → NoNetwork (r.state j) p
  files : ∀ h p, (h,p) ∈ fileCalls r k n → p ≠ 1 →
    ∃ i f a j, ForkAt r k i f a j ∧ ExecAt r k j h p a ∧
      ∀ l q, (l,q) ∈ fileCalls r k n → ExecAt r k j l q a → h = l

theorem Children.execIssues (children : Children r k n) (main : ParentCalls r k n) :
    ExecIssues r k (k+n) := by
  intro h p lo hi call image nr
  have other : p ≠ 1 := fun eq => main.noExec h lo hi (eq ▸ call) nr
  have member : (h,p) ∈ fileCalls r k n :=
    mem_fileCalls.mpr ⟨lo,hi,call,image,.inr (.inl (by rw [nr]; decide))⟩
  obtain ⟨i,f,a,_,parent,child,_⟩ := children.files h p member other
  obtain ⟨accepted,birth,_⟩ := parent.child child
  exact ⟨i,f,a,accepted,parent.tool,birth,child.args⟩

theorem byIssue (r : KernelRun) (k n d : Nat) :
    (rows r k n d).Pairwise (fun x y => x.1 < y.1) := by
  classical
  apply List.Pairwise.filter
  unfold fileCalls
  apply List.pairwise_filterMap.mpr
  apply List.pairwise_lt_range.imp
  intro x y lt u hu v hv
  obtain ⟨p,_,pu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨q,_,qv⟩ := Option.bind_eq_some_iff.mp hv
  split at pu <;> try contradiction
  split at qv <;> try contradiction
  rw [← Option.some.inj pu,← Option.some.inj qv]
  exact Nat.add_lt_add_left lt k

private theorem preceding (children : Children r k n)
    (member : (h,p) ∈ rows r k n d) (other : p ≠ 1) :
    ∃ j, (j,1) ∈ rows r k n d ∧ j < h := by
  obtain ⟨file,ranked⟩ := List.mem_filter.mp member
  obtain ⟨_,_,_,j,parent,child,_⟩ := children.files h p file other
  obtain ⟨_,applied,_,_,before,_⟩ := child.birth
  have earlier := Nat.lt_trans applied.order before
  have ht := (mem_fileCalls.mp file).2.1
  refine ⟨j,List.mem_filter.mpr ⟨mem_fileCalls.mpr ⟨parent.low,Nat.lt_trans earlier ht,
    parent.call,.inl rfl,.inr (.inl (by rw [parent.nr]; decide))⟩,?_⟩,earlier⟩
  have same : rank r k (j,1) = rank r k (h,p) :=
    parent.accepted.1.1.trans (parent.child child).1.1.1.symm
  rw [same]
  exact ranked

private theorem nextExec (children : Children r k n)
    (main : ParentCalls r k n) (frame : (frames r k n)[i]? = some f)
    (prepared : Tools.prepare f = some a) (tool : a.tool = .run)
    (first : (j,1) ∈ rows r k n (i+1)) (member : (h,p) ∈ rows r k n (i+1))
    (lt : j < h) :
    ExecAt r k j h p a ∧
      ∀ l q, (l,q) ∈ fileCalls r k n → ExecAt r k j l q a → h = l := by
  obtain ⟨_,only⟩ := main.files i f a frame prepared tool j first
  have other : p ≠ 1 := by
    intro eq
    subst p
    exact Nat.ne_of_lt lt (only h member)
  obtain ⟨file,ranked⟩ := List.mem_filter.mp member
  obtain ⟨idx,g,b,u,parent,child,uniq⟩ := children.files h p file other
  have accepted := (parent.child child).1
  have hit : rank r k (h,p) = i+1 := eq_of_beq ranked
  have eq := Nat.succ.inj (accepted.1.1.symm.trans hit)
  subst idx
  have bound := (mem_fileCalls.mp file).2.1
  have fg := Option.some.inj ((ProcessTools.current_at_cut accepted.1 (Nat.le_of_lt bound)).symm.trans frame)
  subst g
  have ba := Option.some.inj (parent.accepted.2.1.symm.trans prepared)
  subst b
  obtain ⟨_,applied,_,_,before,_⟩ := child.birth
  have earlier := Nat.lt_trans applied.order before
  have ju := only u (List.mem_filter.mpr ⟨mem_fileCalls.mpr ⟨parent.low,Nat.lt_trans earlier bound,
    parent.call,.inl rfl,.inr (.inl (by rw [parent.nr]; decide))⟩,
    beq_iff_eq.mpr parent.accepted.1.1⟩)
  subst u
  exact ⟨child,uniq⟩

theorem command (files : Files.History Spec.Runtime.large r.state k (k+n))
    (main : ParentCalls r k n) (children : Children r k n) :
    Command r k n .run := by
  intro i f a frame prepared tool
  have order := byIssue r k n (i+1)
  cases all : rows r k n (i+1) with
  | nil => exact noRows tool all
  | cons x xs =>
    obtain ⟨j,p⟩ := x
    rw [all,List.pairwise_cons] at order
    have first : (j,p) ∈ rows r k n (i+1) := by rw [all]; exact List.mem_cons_self
    have parent : p = 1 := by
      apply Classical.byContradiction
      intro other
      obtain ⟨u,earlier,lt⟩ := preceding children first other
      rw [all] at earlier
      rcases List.mem_cons.mp earlier with eq | more
      · exact other (Prod.mk.inj eq).2.symm
      · exact Nat.lt_irrefl _ (Nat.lt_trans lt (order.1 _ more))
    subst p
    have fork := (main.files i f a frame prepared tool j first).1
    cases xs with
    | nil => exact oneRow fork all
    | cons y ys =>
      obtain ⟨h,q⟩ := y
      have later : ∀ z ∈ (h,q)::ys, z ∈ rows r k n (i+1) := by
        intro z hz
        rw [all]
        exact List.mem_cons_of_mem _ hz
      obtain ⟨ex,uniq⟩ := nextExec children main frame prepared tool first
        (later (h,q) List.mem_cons_self) (order.1 _ List.mem_cons_self)
      cases ys with
      | nil => exact twoRows files fork ex all
      | cons z zs =>
        obtain ⟨l,w⟩ := z
        have mem : (l,w) ∈ (h,q)::(l,w)::zs := List.mem_cons_of_mem _ List.mem_cons_self
        have second := (nextExec children main frame prepared tool first
          (later _ mem) (order.1 _ mem)).1
        have lt : h < l := (List.pairwise_cons.mp order.2).1 _ List.mem_cons_self
        exact (Nat.ne_of_lt lt (uniq l w (List.mem_filter.mp (later _ mem)).1 second)).elim

theorem run (files : Files.History Spec.Runtime.large r.state k (k+n))
    (main : ParentCalls r k n) (children : Children r k n) : Run r k n :=
  ⟨command files main children,children.execIssues main,children.net⟩

end Harness.Proofs.ProcessWorkRun
