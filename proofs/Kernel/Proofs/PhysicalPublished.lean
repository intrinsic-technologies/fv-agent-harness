import Kernel.Spec.Guarantees.BootConsoleStep

namespace Kernel.Proofs.Direct.PhysicalBoot
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {s t : TraceStates} {o p : TraceEvents} {n : Nat}

theorem prefix_eq {α : Type} {f g : Nat → List α} (h : ∀ k < n, f k = g k) :
    prefixEvents f n = prefixEvents g n := by
  unfold prefixEvents
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    simp [List.range_succ, prev, h n (Nat.lt_succ_self n)]

private theorem link (states : ∀ j ≤ n, s j = t j) (obs : ∀ j < n, o j = p j)
    (h : ObservedLinkUp s o n) : ObservedLinkUp t p n := by
  obtain ⟨d,u,c,a,m,b,r,hd,hu,hc,ha,hm,hb,hr,rest⟩ := h
  refine ⟨d,u,c,a,m,b,r,hd,hu,hc,ha,hm,hb,hr,?_⟩
  simpa (config := { contextual := true }) (disch := omega) only [states, obs] using rest

theorem published {online : Bool} (states : ∀ j ≤ n, s j = t j) (obs : ∀ j < n, o j = p j)
    (h : PublishedStatus s o n online) : PublishedStatus t p n online := by
  unfold PublishedStatus at *
  rw [← states n (Nat.le_refl _)]
  exact ⟨h.1, h.2.trans (and_congr_right fun _ =>
    ⟨link states obs, link (fun _ hj => (states _ hj).symm) (fun _ hj => (obs _ hj).symm)⟩)⟩

private theorem ready {e : PlatformEnv} {mask : UInt8}
    (states : ∀ j ≤ n, s j = t j) (obs : ∀ j < n, o j = p j)
    (h : uartReadyFor e s o n mask) : uartReadyFor e t p n mask := by
  obtain ⟨j,lt,poll,port,request,present,bit,quiet⟩ := h
  refine ⟨j,lt,?_⟩
  rw [← states j (Nat.le_of_lt lt), ← states (j + 1) lt]
  refine ⟨poll,port,request,present,bit,?_⟩
  intro k lo hi
  rw [← obs k hi]
  exact quiet k lo hi

theorem consoleStep {d : Destination} {w : InitialWorld} {e : PlatformEnv} {before after : Prop}
    (states : ∀ j ≤ n, s j = t j) (obs : ∀ j < n, o j = p j)
    (advance : after → before ∧ o n = p n)
    (h : BootConsoleStep d w e s o n before) : BootConsoleStep d w e t p n after := by
  have log : prefixEvents (fun k => (o k).uartWrites) n =
      prefixEvents (fun k => (p k).uartWrites) n :=
    prefix_eq fun k hk => congrArg StepObs.uartWrites (obs k hk)
  obtain ⟨ring,report,init,tx⟩ := h
  unfold BootConsoleStep
  dsimp only
  rw [← log]
  refine ⟨?_,?_,?_,?_⟩
  · intro next wrote
    obtain ⟨cov,same⟩ := advance next
    rw [← same] at wrote
    obtain ⟨here,prior⟩ := ring cov wrote
    rw [← states n (Nat.le_refl _)]
    refine ⟨here,?_⟩
    intro j le
    rw [← states j le]
    exact prior j le
  · intro wrote
    obtain ⟨j,lt,hv,online,count,pc,cpl,cnt,bound,status,cpu,output⟩ := report wrote
    refine ⟨j,lt,hv,online,count,?_⟩
    rw [← states j (Nat.le_of_lt lt)]
    exact ⟨pc,cpl,cnt,bound,published (fun k le => states k (Nat.le_trans le (Nat.le_of_lt lt)))
      (fun k hk => obs k (Nat.lt_trans hk lt)) status,cpu,output⟩
  · intro next empty wrote
    obtain ⟨cov,same⟩ := advance next
    rw [← same] at wrote
    exact ready states obs (init cov empty wrote)
  · intro next u hu transmit
    obtain ⟨cov,same⟩ := advance next
    rw [← same] at hu
    rw [← same, ← states n (Nat.le_refl _)]
    obtain ⟨one,pc,poll⟩ := tx cov u hu transmit
    exact ⟨one,pc,ready states obs poll⟩

end Kernel.Proofs.Direct.PhysicalBoot
