import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessServiceCallsBoundary

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Proofs.ProcessScrub (Step Regular Scratch Wiping AtCall Cut)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {i j k l t : Nat} {s u : Slot.CPU}

private theorem extend (old : HighSys.History r k i)
    (steps : During (Step r k t) i l) (hi : l ≤ t) (here : Boundary r l u) :
    HighSys.History r k l := by
  intro j kj jl call
  rcases Nat.lt_or_ge j i with early | late
  · exact old j kj early call
  have step := steps j late jl
  have ok := step.allowed call
  have no : nr r.state j ≠ 25 := fun eq => step.exited call eq l jl hi here.user
  simp only [List.mem_cons] at ok ⊢
  exact ok.imp_right fun rest => rest.imp_right fun last => last.resolve_left no

theorem history (steps : During (Step r k t) k i) (hi : i ≤ t) (here : Boundary r i s) :
    HighSys.History r k i :=
  extend (fun _ lo lt => by omega) steps hi here

theorem Visit.transport (h : Visit r k t i s) (lo : i ≤ l) (hi : l ≤ t)
    (steps : During (Step r k t) i l) (here : Boundary r l u) (scratch : Scratch u) :
    Visit r k t l u :=
  ⟨Nat.le_trans h.lo lo,hi,here,extend h.history steps hi here,scratch⟩

theorem Live.transport (h : Live r k t i s) (lo : i ≤ l) (hi : l ≤ t)
    (steps : During (Regular r k t) i l) (here : Boundary r l u) (scratch : Scratch u) :
    Live r k t l u := by
  refine ⟨h.toVisit.transport lo hi (fun j a b => (steps j a b).1) here scratch,?_⟩
  obtain ⟨a,ka,ai,arrive,prior⟩ := h.launch
  refine ⟨a,ka,Nat.lt_of_lt_of_le ai lo,arrive,?_⟩
  rintro ⟨j,aj,jl,wipe,target⟩
  rcases Nat.lt_or_ge j i with early | late
  · exact prior ⟨j,aj,early,wipe,target⟩
  · exact (steps j late jl).2 wipe target

theorem regularBind {Q R : Nat → Prop}
    (h : Through (Regular r k t) (fun j => ¬ AtCall r j) i t Q)
    (f : ∀ l, i ≤ l → l ≤ t → During (Regular r k t) i l → Q l → Stage r k t l R) :
    Stage r k t i R := by
  rcases h with ⟨done,quiet⟩ | ⟨l,lo,hi,steps,last⟩
  · exact .inl ⟨fun j a b => (done j a b).1,fun call => (quiet call).elim⟩
  · exact (f l lo hi steps last).prepend lo fun j a b => (steps j a b).1

theorem Terminal.finish {Q : Nat → Prop} (h : Terminal r k t i) :
    Stage r k t i Q := by
  rcases h with done | ⟨_,_,_,_,bad⟩
  · exact .inl done
  · exact bad.elim

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
