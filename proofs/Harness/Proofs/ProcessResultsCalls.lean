import Harness.Proofs.ProcessResultsCut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ProcessResults
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open _root_.JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open ResultIO (Event Calls)

variable {r : KernelRun} {k j l i : Nat} {f : Frame} {es : List ResultIO.Event}

structure Past (r : KernelRun) (k j i : Nat) (f : Frame) (es : List ResultIO.Event) : Prop where
  lo : k ≤ j
  current : ToolIO.Current r k j i f
  calls : Calls r k i f j es

theorem same_command (a : ToolIO.Current r k j i f)
    (b : ToolIO.Current r k l i f) (order : j ≤ l) :
    Pipes.taken r k (j-k) .command = Pipes.taken r k (l-k) .command := by
  obtain ⟨size,_,seen⟩ := a
  obtain ⟨size',_,seen'⟩ := b
  obtain ⟨tail,eq⟩ := ProcessTools.frames_mono r k (show j-k ≤ l-k by omega)
  have len := congrArg List.length eq
  rw [List.length_append] at len
  have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
  rw [empty,List.append_nil] at eq
  rw [seen,seen',eq]

theorem Past.received (lo : k ≤ j) (next : Next r.state 1 j l)
    (current : ToolIO.Current r k l i f)
    (more : (Pipes.taken r k (j-k) .command).length < (Pipes.taken r k (l-k) .command).length) :
    Past r k l i f [] := by
  have lt := next.order
  refine ⟨by omega,current,by simp,by simp,?_⟩
  rintro t ⟨_,hi,atT,call⟩
  have le : t ≤ j := Nat.le_of_not_gt fun h => next.away t h hi ⟨call.1,call.2.1⟩
  have same := same_command atT current (Nat.le_of_lt hi)
  have short := (Pipes.longer (show t-k ≤ j-k by omega) r k .command).2.length_le
  rw [same] at short
  omega

theorem Past.quiet (h : Past r k j i f es) (next : Next r.state 1 j l)
    (same : Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command)
    (localStep : ¬ Call large r.state 1 j) :
    Past r k l i f es := by
  have lt := next.order
  obtain ⟨lo,current,order,all,complete⟩ := h
  refine ⟨by omega,ProcessTools.current_later current same,order,?_,?_⟩
  · intro e hit
    obtain ⟨⟨start,stop,cur,issued⟩,edge,bound⟩ := all e hit
    exact ⟨⟨start,by omega,cur,issued⟩,edge,by omega⟩
  · rintro t ⟨start,stop,cur,issued⟩
    rcases Nat.lt_trichotomy t j with before | eq | after
    · exact complete t ⟨start,before,cur,issued⟩
    · exact False.elim (localStep (eq ▸ issued))
    · exact False.elim (next.away t after stop ⟨issued.1,issued.2.1⟩)

theorem Past.call (h : Past r k j i f es) (next : Next r.state 1 j l)
    (same : Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command)
    (op : Call large r.state 1 j) :
    Past r k l i f (es ++ [⟨j,l⟩]) := by
  have lt := next.order
  obtain ⟨lo,current,order,all,complete⟩ := h
  refine ⟨by omega,ProcessTools.current_later current same,
    List.pairwise_append.mpr ⟨order,by simp,?_⟩,?_,?_⟩
  · intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact (all _ ha).2.2
  · intro e hit
    rcases List.mem_append.mp hit with old | new
    · obtain ⟨⟨start,stop,cur,issued⟩,edge,bound⟩ := all e old
      exact ⟨⟨start,by omega,cur,issued⟩,edge,by omega⟩
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨⟨lo,lt,current,op⟩,next,Nat.le_refl _⟩
  · rintro t ⟨start,stop,cur,issued⟩
    rcases Nat.lt_trichotomy t j with before | eq | after
    · obtain ⟨e,hit,atT⟩ := complete t ⟨start,before,cur,issued⟩
      exact ⟨e,List.mem_append_left _ hit,atT⟩
    · exact ⟨⟨j,l⟩,List.mem_append_right _ List.mem_cons_self,eq.symm⟩
    · exact False.elim (next.away t after stop ⟨issued.1,issued.2.1⟩)

end JobChannel.HTTPS.Agent.ProcessResults
