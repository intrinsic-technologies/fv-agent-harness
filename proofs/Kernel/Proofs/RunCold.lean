import Kernel.Proofs.RunReplay
import Kernel.Proofs.IngressRunPaging

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunCold
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {k n : Nat} {Z : Resume.Post} {I : Invariant}

def Before (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) (Z : Resume.Post) (k : Nat) : Prop :=
  ∀ j ≤ k, ¬ ColdPhase.Exit w e sig b n Z j

theorem nextPath (hb : Booted pin w e b) (plan : ColdPhase.Plan w e sig b n 0 b Z)
    (ip : ∀ {j c}, Z j c → inText c.cpu.RIP)
    (early : Before w e sig b n Z k) : Nmi.Path w e sig b (k+1) := by
  rcases plan.until (Nat.zero_le (k+1)) with ⟨j,c,path,lo,hi,atC,done⟩ | ⟨c,path⟩
  · rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact (early j (Nat.le_of_lt_succ lt) (ColdPhase.exitAt hb ip atC lo done)).elim
    · exact atC.actual
  · have eq := (path.traced (b₀ := b) rfl covered_zero).2.1
    subst c
    exact path

theorem next (hb : Booted pin w e b) (plan : ColdPhase.Plan w e sig b n 0 b Z)
    (ip : ∀ {j c}, Z j c → inText c.cpu.RIP)
    (early : Before w e sig b n Z k) :
    let a := traceWith e sig b k
    let d := traceWith e sig b (k+1)
    let o := obsWith e sig b k
    Edge e sig k a d o ∧ RunEdge w e sig k a d o ∧ RunControl d ∧
      (Before w e sig b n Z (k+1) ∨ ColdPhase.Exit w e sig b n Z (k+1)) := by
  have h := nextPath hb plan ip early
  have checked := Nmi.atStep h (Nat.lt_succ_self k)
  have withEdge := Span.map h (Q := fun i x y z => Edge e sig i x y z)
    (fun _ _ _ _ edge _ => edge)
  have edge := (withEdge.traced (b₀ := b) rfl covered_zero).2.2 k (Nat.zero_le _)
    (Nat.lt_succ_self _)
  refine ⟨edge,.cold checked,?_⟩
  by_cases done : ColdPhase.Exit w e sig b n Z (k+1)
  · exact ⟨⟨fun _ => ip done.2.2.2,checked.cold.masked⟩,.inr done⟩
  · have rest : Before w e sig b n Z (k+1) := by
      intro j le
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact early j (Nat.le_of_lt_succ lt)
      · exact done
    have look := Nmi.atStep (nextPath hb plan ip rest) (Nat.lt_succ_self (k+1))
    exact ⟨⟨fun _ => look.cold.text,checked.cold.masked⟩,.inl rest⟩

def Finish (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Resume.Post :=
  fun j d => Paging.Done e sig b j d ∧ RunIngress.Cold.Kept b d

omit [Kernel.Proofs.NetworkConfig] in
theorem Finish.text (h : Finish e sig b k c) : inText c.cpu.RIP :=
  Paging.Done.text h.1

theorem plan (hb : Booted pin w e b) (sig : SignalSchedule) :
    ColdPhase.Plan w e sig b (72 + Paging.cost) 0 b (Finish e sig b) :=
  (RunIngress.Cold.paging hb sig).weaken fun ⟨a,done⟩ => ⟨a.toAt,done,a.dma⟩

def Exit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) :=
  Paging.Exit w e sig b j ∧ RunIngress.Cold.Kept b (traceWith e sig b j)

theorem exitOfDone (h : ColdPhase.Exit w e sig b (72 + Paging.cost) (Finish e sig b) k) :
    Exit w e sig b k :=
  ⟨Paging.exitOfDone ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩

theorem Exit.atCold (h : Exit w e sig b k) :
    RunIngress.Cold.At w e sig b k (traceWith e sig b k) :=
  ⟨h.1.2.2.1,h.2⟩

def InPhase (I : Invariant) : Invariant := fun w e sig b k x =>
  Before w e sig b (72 + Paging.cost) (Finish e sig b) k ∨ I w e sig b k x

theorem attach
    (start : ∀ {w e sig b j}, Booted pin w e b → Exit w e sig b j →
      I w e sig b j (traceWith e sig b j))
    (step : ∀ {w e sig b k x}, Resume.Boundary (RunPrefix I) w e sig b k x →
      UserGap e (raiseSignal (sig k) x) ∨
      ∃ y o, Edge e sig k x y o ∧ RunEdge w e sig k x y o ∧ RunControl y ∧
        I w e sig b (k+1) y) : RunRules (InPhase I) := by
  constructor
  · intro w e b _ sig
    left
    intro j le out
    have lo := out.1
    omega
  · intro w e sig b k x cur
    rcases cur.inv.2 with early | active
    · have eq := cur.atIndex
      subst x
      obtain ⟨edge,checked,post,more⟩ := next cur.boot (plan cur.boot sig)
        Finish.text early
      exact .inr ⟨_,_,edge,checked,post,
        more.imp_right (fun done => start cur.boot (exitOfDone done))⟩
    · rcases step ⟨cur.boot,cur.covered,cur.atIndex,⟨cur.inv.1,active⟩,cur.intact,cur.cfg⟩ with
        gap | ⟨y,o,edge,checked,post,more⟩
      · exact .inl gap
      · exact .inr ⟨y,o,edge,checked,post,.inr more⟩

end Kernel.Proofs.Direct.RunCold
