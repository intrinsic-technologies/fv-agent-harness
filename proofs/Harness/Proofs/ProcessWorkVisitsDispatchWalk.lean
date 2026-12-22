import Harness.Proofs.ProcessWorkVisitsDispatchSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Main.Invoke
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next User)
open Harness.Spec.Runtime Harness.Spec.Headline ToolsShared
open _root_.JobChannel.Harness
open JobChannel.Startup
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ProcessResults (Past)

variable {r : KernelRun} {k n i j u l b : Nat} {f : Frame} {s t : CPU}

structure Watch (r : KernelRun) (k n u : Nat) : Prop where
  kernel : Kernel
  cov : r.Covered (k+n)
  motion : Follows r k n 1
  ownership : ∃ who, CommandIssues r k n who
  hi : u ≤ k+n
  user : User r.state u 1

structure Reached (r : KernelRun) (k i j u : Nat) (f : Frame) (l : Nat) (s : CPU) : Prop where
  lo : j ≤ l
  hi : l ≤ u
  quiet : ∀ h, j ≤ h → h < l → ¬ Call large r.state 1 h
  past : Past r k l i f []
  active : Active r l 1 s

def Pending (r : KernelRun) (k n i j u : Nat) (f : Frame) : Prop :=
  CommandVisit r k u ∧ Past r k u i f [] ∧
    ∀ h, j ≤ h → h ≤ u → h < k+n → ¬ Call large r.state 1 h

private theorem Watch.next (w : Watch r k n u) (start : User r.state l 1) (lt : l < u) :
    ∃ b, b ≤ u ∧ Next r.state 1 l b := by
  have seen : ∃ b, l < b ∧ b ≤ u ∧ User r.state b 1 := ⟨u,lt,Nat.le_refl _,w.user⟩
  obtain ⟨b,low,hi,stop⟩ := seen
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases earlier : ∃ x, l < x ∧ x < b ∧ User r.state x 1
    · obtain ⟨x,lo,before,visit⟩ := earlier
      exact ih x before lo (by omega) visit
    have bound := Nat.le_trans hi w.hi
    exact ⟨b,hi,start,low,fun x lo before visit => earlier ⟨x,lo,before,visit⟩,stop,
      (tools_pid w.kernel (w.cov.mono bound) stop).trans
        (tools_pid w.kernel (w.cov.mono (by omega)) start).symm⟩

private theorem Reached.advance (h : Reached r k i j u f l s) (w : Watch r k n u)
    (hi : b ≤ u) (edge : Next r.state 1 l b) (miss : ¬ Call large r.state 1 l)
    (active : Active r b 1 t) : Reached r k i j u f b t := by
  obtain ⟨_,owns⟩ := w.ownership
  have same := taken_same owns edge.start edge.away (Nat.le_of_lt edge.order)
    (Nat.le_trans hi w.hi) (fun call _ _ => miss call)
  refine ⟨Nat.le_trans h.lo (Nat.le_of_lt edge.order),hi,?_,h.past.quiet edge same miss,active⟩
  intro d lo lt call
  rcases Nat.lt_trichotomy d l with old | rfl | later
  · exact h.quiet d lo old call
  · exact miss call
  · exact edge.away d later lt ⟨call.1,call.2.1⟩

theorem Reached.step (h : Reached r k i j u f l s) (w : Watch r k n u)
    (go : ToolsTrace.Step s t)
    (view : ∀ {m}, Reached r k i j u f m s → CommandVisit r k m) :
    Pending r k n i j u f ∨ ∃ b, l < b ∧ Reached r k i j u f b t := by
  suffices all : ∀ d m, l ≤ m → u-m = d → Reached r k i j u f m s →
      Pending r k n i j u f ∨ ∃ b, l < b ∧ Reached r k i j u f b t from
    all _ _ (Nat.le_refl _) rfl h
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro m le left now
    rcases Nat.eq_or_lt_of_le now.hi with last | before
    · subst m
      refine .inl ⟨view now,now.past,?_⟩
      intro a lo hi bound
      rcases Nat.eq_or_lt_of_le hi with rfl | earlier
      · exact (w.motion _ now.past.lo bound s t now.active go).1
      · exact now.quiet a lo earlier
    obtain ⟨miss,move⟩ := w.motion m now.past.lo (Nat.lt_of_lt_of_le before w.hi) s t now.active go
    obtain ⟨b,hi,edge⟩ := w.next now.active.user before
    have lt := edge.order
    rcases move b (Nat.le_trans hi w.hi) edge with retry | done
    · exact ih (u-b) (by omega) b (by omega) rfl (now.advance w hi edge miss retry)
    exact .inr ⟨b,by omega,now.advance w hi edge miss done⟩

private theorem Reached.path {guard : CPU → Prop}
    (h : Reached r k i j u f l s) (w : Watch r k n u) (p : Path guard s t)
    (view : ∀ {m x y}, Reached r k i j u f m x → guard x → ToolsTrace.Step x y →
      Path guard y t → CommandVisit r k m) :
    Pending r k n i j u f ∨ ∃ b, l ≤ b ∧ Reached r k i j u f b t := by
  revert view
  induction p generalizing l with
  | nil => exact fun _ => .inr ⟨l,Nat.le_refl _,h⟩
  | cons g go tail ih =>
    intro view
    rcases h.step w go (fun now => view now g go tail) with cut | ⟨m,lt,there⟩
    · exact .inl cut
    rcases ih there view with cut | ⟨b,le,last⟩
    · exact .inl cut
    exact .inr ⟨b,Nat.le_trans (Nat.le_of_lt lt) le,last⟩

theorem Reached.ordinary (h : Reached r k i j u f l s) (w : Watch r k n u)
    (p : Path OffGate s t) :
    Pending r k n i j u f ∨ ∃ b, l ≤ b ∧ Reached r k i j u f b t :=
  h.path w p fun now off _ _ => .inl ⟨_,now.active,off⟩

theorem Reached.parser (h : Reached r k i j u f l s) (w : Watch r k n u)
    (p : Path (Guarded f) s t) (endAt : Selected f t) :
    Pending r k n i j u f ∨ ∃ b, l ≤ b ∧ Reached r k i j u f b t :=
  h.path w p fun now guard go tail =>
    .inr ⟨i,f,_,t,now.active,now.past.current,.cons guard go tail,endAt⟩

theorem Reached.accept {a : Tools.Action} {x : CPU}
    (h : Reached r k i j u f l s) (w : Watch r k n u)
    (dest : Selected f s) (parsed : Tools.prepare f = some a)
    (go : ToolsTrace.Step s x) (tail : Path OffGate x t) :
    Pending r k n i j u f ∨
      ∃ b, Reached r k i j u f b t ∧ ToolIO.Accepted r k b i f a := by
  rcases h.step w go (fun now =>
      .inr ⟨i,f,s,s,now.active,now.past.current,.nil _,dest⟩) with cut | ⟨m,lt,there⟩
  · exact .inl cut
  rcases there.ordinary w tail with cut | ⟨b,le,last⟩
  · exact .inl cut
  have ip := dest.ip
  rw [parsed] at ip
  have site : ToolIO.Dispatch r l := ⟨h.active.user,h.active.toSample.ip.trans ip⟩
  exact .inr ⟨b,last,last.past.current,parsed,Tools.prepare_safe parsed,l,h.past.lo,
    Nat.lt_of_lt_of_le lt le,site,h.past.current⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main.Invoke
