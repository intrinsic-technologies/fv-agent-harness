import Harness.Proofs.ProcessDisclosureFirst
import Harness.Proofs.ProcessDisclosureHolders

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace Harness.Proofs.ProcessDisclosure.Capture
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Next User Away pid)
open JobChannel.HTTPS.Agent
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.CoreTransfer JobChannel.Startup JobChannel.Gate ToolsShared
open Harness.Spec.Runtime
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

inductive ToClose (last : CPU) : CPU → Prop
  | done : ToClose last last
  | step {s t : CPU} : ToolsTrace.Step s t → ToClose last t → ToClose last s

variable {r : KernelRun} {k n birth stop a j : Nat} {q : Fin 16}
    {s t u : CPU} {c : Region} {active : Nat → CPU → Prop}

theorem ToClose.before (path : ToolsTrace.LocalPath c s t) (finish : ToClose u t) : ToClose u s := by
  induction path with
  | nil => exact finish
  | cons _ h _ ih => exact .step h (ih finish)

structure ChildSteps (r : KernelRun) (k n : Nat) (q : Fin 16)
    (active : Nat → CPU → Prop) : Prop where
  visit : ∀ l s, active l s → User r.state l q
  args : ∀ l s, active l s → (r.state l).cpu.GPR[0] = gpr s 0 ∧ (r.state l).cpu.GPR[7] = gpr s 7
  follows : ∀ l, k ≤ l → l < k+n → ∀ s t, active l s → ToolsTrace.Step s t →
    ¬ ProcessView.Call large r.state q l ∧
      ∀ m, m ≤ k+n → Next r.state q l m → active m s ∨ active m t
  retry : ∀ l m, k ≤ l → m ≤ k+n → Next r.state q l m → ∀ s, active l s →
    s.RIP = pcAt 0x20a3 → Loaded s.external → ¬ ProcessView.Call large r.state q l → active m s

private theorem nextInside (start : User r.state a q) (endAt : User r.state j q)
    (lt : a < j) (held : ∀ u, a ≤ u → u ≤ j → pid r.state u q = pid r.state j q) :
    ∃ u, u ≤ j ∧ Next r.state q a u := by
  have first : ∀ b, a < b → b ≤ j → User r.state b q →
      ∃ u, u ≤ j ∧ Next r.state q a u := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro lo hi user
      by_cases gap : Away r.state q a b
      · exact ⟨b,hi,start,lo,gap,user,
          (held b (Nat.le_of_lt lo) hi).trans (held a (Nat.le_refl _) (by omega)).symm⟩
      · apply Classical.byContradiction
        intro none
        apply gap
        intro m lower upper atM
        exact none (ih m upper lower (by omega) atM)
  exact first j lt (Nat.le_refl _) endAt

theorem ChildSteps.first (follow : ChildSteps r k n q active)
    (init : InitialCall r birth q j) (hi : j < k+n)
    (held : ∀ u, birth < u → u ≤ j → pid r.state u q = pid r.state j q)
    (lower : k ≤ a) (lo : birth < a) (le : a ≤ j) (here : active a s)
    (path : ToClose t s) (ip : t.RIP = pcAt 0x20a3) (code : Loaded t.external) :
    active j t := by
  obtain ⟨_,_,call,earlier⟩ := init
  generalize hd : j-a = d
  induction d using Nat.strongRecOn generalizing a s with
  | ind d ih =>
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · cases path with
      | done => exact here
      | step step _ => exact ((follow.follows _ lower hi _ _ here step).1 call).elim
    obtain ⟨m,upper,next⟩ := nextInside (follow.visit _ _ here) ⟨call.1,call.2.1⟩ lt
      (fun u l => held u (Nat.lt_of_lt_of_le lo l))
    have after := next.order
    have less : j-m < d := by omega
    have go : ∀ {x}, active m x → ToClose t x → active j t := fun {x} atM rest =>
      ih (j-m) less (a := m) (s := x) (by omega) (by omega) upper atM rest rfl
    cases path with
    | done =>
      have same := follow.retry a m lower (by omega) next _ here ip code (earlier a lo lt)
      exact go same .done
    | step step rest =>
      rcases (follow.follows a lower (by omega) _ _ here step).2 m (by omega) next with
        interrupted | advanced
      · exact go interrupted (.step step rest)
      · exact go advanced rest

theorem ChildSteps.closed (follow : ChildSteps r k n q active)
    (init : InitialCall r birth q j) (hi : j < k+n)
    (held : ∀ v, birth < v → v ≤ j → pid r.state v q = pid r.state j q)
    (lower : k ≤ a) (lo : birth < a) (le : a ≤ j) (here : active a s)
    (start : ForkReturn s) :
    ∃ u, active j u ∧ u.RIP = pcAt 0x20a3 ∧ u.external = s.external ∧
      gpr u = setReg (setReg (gpr s) 7 2) 0 5 ∧
      (r.state j).cpu.GPR[0] = 5 ∧ (r.state j).cpu.GPR[7] = 2 := by
  obtain ⟨t,u,br,mov,regs⟩ := start.closeResult
  have path : ToClose u s := ToClose.before br.route (ToClose.before mov.route .done)
  have mem := mov.mem.trans br.mem
  have atCall := follow.first init hi held lower lo le here path mov.rip (mem.symm ▸ start.code)
  have args := follow.args j u atCall
  rw [regs] at args
  exact ⟨u,atCall,mov.rip,mem,regs,args⟩

end Harness.Proofs.ProcessDisclosure.Capture
