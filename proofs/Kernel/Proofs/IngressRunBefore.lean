import Kernel.Proofs.IngressRunStages

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b a c x y : PlatformState} {i k n : Nat} {J : Strengthening} {I : Invariant}
  {t u : BusCpu}

structure BeforePosts (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (a : PlatformState) : Prop where
  path : Span e sig (ColdRx e sig) 0 b i a

namespace BeforePosts

omit [Kernel.Proofs.NetworkConfig] in
theorem same (h : BeforePosts e sig b n c) (rx : Rx) (le : k ≤ n) :
    traceWith (withRx e rx) sig b k = traceWith e sig b k :=
  congrArg Prod.fst (h.path.rxPrefix rx k le).1

theorem ticks (h : BeforePosts e sig b n c) (hb : Booted pin w e b) (le : k ≤ n) :
    (traceWith e sig b k).stepNum = k ∧ (traceWith e sig b k).tsc = e.clock.sample k := by
  have steps := (h.path.map (Q := Edge e sig) fun _ _ _ _ edge _ => edge).traced
    (b₀ := b) rfl covered_zero
  induction k with
  | zero => exact ⟨(entry hb).step,(entry hb).ticks⟩
  | succ k ih =>
    obtain ⟨idx,tick⟩ := ih (by omega)
    exact (steps.2.2 k (Nat.zero_le _) le).clock idx tick

theorem pair (h : BeforePosts e sig b n c) (hb : Booted pin w e b) (le : k ≤ n) :
    Pair (Stage J) w e rx sig b k (traceWith e sig b k) (traceWith (withRx e rx) sig b k) := by
  have hist : ProducerHistory e rx sig b k := by
    intro i hi
    unfold produced
    rw [h.same rx (by omega : i ≤ n)]
  rw [h.same rx le]
  obtain ⟨idx,tick⟩ := h.ticks hb le
  exact ⟨⟨hist,fun _ => Iff.rfl,.inl (.refl _)⟩,idx,idx,tick,tick,rfl,rfl,rfl,
    fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end BeforePosts

theorem Context.earlyEffects (h : Context I (Stage J) w e rx sig b k x y)
    (pre : BeforePosts e sig b (k+1) c)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage J) w e rx sig b k x y t u := by
  have identical : x = y :=
    h.left.actual.symm.trans ((pre.same rx (Nat.le_succ k)).symm.trans h.right.actual)
  subst y
  have same : t = u := RunSecurity.bus_unique left right
  subst u
  refine h.effectsOfTwin (.refl _) (fun _ => Iff.rfl) left ⟨rfl,rfl,rfl,fun _ => .inl rfl⟩ ?_
  have next := (pre.pair (J := J) (rx := rx) h.left.initial (Nat.le_refl _)).extra
  have l := left.retire
  have r := right.retire
  rw [← h.left.actual] at l
  rw [← h.right.actual] at r
  rw [(next_trace (e := e) (sig := sig) (b₀ := b) (k := k) l).1,
    (next_trace (e := withRx e rx) (sig := sig) (b₀ := b) (k := k) r).1,
    h.left.actual,h.right.actual] at next
  exact next

end Kernel.Proofs.Direct.RunIngress
