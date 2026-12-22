import Harness.Proofs.MultiTurnReplay

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq
open _root_.JobChannel.Harness Controller Controller.Dispatch JobChannel.CoreTransfer JobChannel.Gate
open Pipes (Tape)
open Core (CPU)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Clock (cut hit : Nat → Nat) : Prop where
  zero : cut 0 = 0
  order : ∀ i, cut i ≤ hit i
  next : ∀ i, cut (i+1) = hit i + 1

variable {cut hit : Nat → Nat} {i j n t : Nat} {log : Tape} {d : Pipe}
  {data : Bytes} {s z origin : CPU} {signals rest : List Signal} {back : Bool}

noncomputable def expand (hit : Nat → Nat) (log : Tape) : Tape := by
  classical
  exact fun t => if h : ∃ i, hit i = t then log (Classical.choose h) else ⟨.idle,true⟩

namespace Clock

theorem mono (c : Clock cut hit) (h : i ≤ j) : cut i ≤ cut j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [c.next]
    exact Nat.le_trans ih (Nat.le_trans (c.order j) (Nat.le_succ _))

theorem earlier (c : Clock cut hit) (h : i < j) : hit i < cut j := by
  have le := c.mono h
  rw [c.next] at le
  exact le

theorem injective (c : Clock cut hit) (h : hit i = hit j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := c.earlier lt
    have := c.order j
    omega
  · exact eq
  · have := c.earlier gt
    have := c.order i
    omega

theorem event (c : Clock cut hit) (log : Tape) (i : Nat) :
    expand hit log (hit i) = log i := by
  have h : ∃ j, hit j = hit i := ⟨i,rfl⟩
  rw [expand,dite_eq_left h,c.injective (Classical.choose_spec h)]

theorem pause (c : Clock cut hit) (log : Tape) (lo : cut i ≤ t) (hi : t < hit i) :
    expand hit log t = ⟨.idle,true⟩ := by
  unfold expand
  apply dite_eq_right
  rintro ⟨j,rfl⟩
  by_cases le : j < i
  · exact Nat.not_le_of_gt (c.earlier le) lo
  · by_cases eq : i = j
    · subst j
      exact Nat.lt_irrefl _ hi
    · have := c.earlier (show i < j by omega)
      have := c.order j
      omega

theorem single (c : Clock cut hit) {evt : Pipes.Transfer} (rows : SingleTape log i t j evt) :
    SingleTape (expand hit log) (cut i) (hit t) (cut j) evt := by
  refine ⟨?_,(c.event log t).trans rows.2⟩
  intro u lo hi ne
  by_cases existsHit : ∃ a, hit a = u
  · obtain ⟨a,rfl⟩ := existsHit
    rw [c.event]
    exact rows.1 _ (Nat.le_of_not_gt fun lt => Nat.not_le_of_gt (c.earlier lt) lo)
      (Nat.lt_of_not_ge fun ge => Nat.not_le_of_gt hi (Nat.le_trans (c.mono ge) (c.order a)))
      (fun eq => ne (congrArg hit eq))
  · rw [expand,dite_eq_right existsHit]

private theorem idleCore (e : Pipe) : Pipes.Transfer.idle.core e = [] := by
  unfold Pipes.Transfer.core
  split <;> rfl

theorem blank (c : Clock cut hit) (h : Core.Unobserved log i j) :
    Core.Unobserved (expand hit log) (cut i) (cut j) := by
  refine ⟨c.mono h.1,?_⟩
  intro u lo hi e
  by_cases existsHit : ∃ a, hit a = u
  · obtain ⟨a,rfl⟩ := existsHit
    rw [c.event]
    apply h.2
    · exact Nat.le_of_not_gt fun lt => Nat.not_le_of_gt (c.earlier lt) lo
    · exact Nat.lt_of_not_ge fun ge => Nat.not_le_of_gt hi (Nat.le_trans (c.mono ge) (c.order a))
  · rw [expand,dite_eq_right existsHit]
    exact idleCore _

theorem contact (c : Clock cut hit) (h : Core.Contact log i j d data) :
    Core.Contact (expand hit log) (cut i) (cut j) d data := by
  cases h with
  | none blank => exact .none (c.blank blank)
  | @one u b left atHit right =>
    have a := c.blank left
    refine .one (t := hit u) ⟨Nat.le_trans a.1 (c.order u),?_⟩ ?_ ?_
    · intro t lo hi e
      by_cases lt : t < cut u
      · exact a.2 t lo lt e
      rw [c.pause log (by omega : cut u ≤ t) hi]
      exact idleCore _
    · rw [c.event]
      exact atHit
    · rw [← c.next]
      exact c.blank right

theorem visit (c : Clock cut hit) (h : Core.Visit log origin d i s signals j z rest back data) :
    Core.Visit (expand hit log) origin d (cut i) s signals (cut j) z rest back data := by
  induction h with
  | cpu user before step _ ih => exact .cpu user before step ih
  | ret pc gap => exact .ret pc (c.blank gap)
  | wait pc gap => exact .wait pc (c.blank gap)
  | park pc gap _ ih => exact .park pc (c.blank gap) ih
  | reply pc ret commit _ ih => exact .reply pc ret (c.contact commit) ih

theorem walk (c : Clock cut hit) (h : Core.Walk log n i s signals) :
    Core.Walk (expand hit log) (cut n) (cut i) s signals := by
  induction h with
  | done gap => exact .done (c.blank gap)
  | step go pc fd visit _ last ih =>
    exact .step go pc fd (c.visit visit) ih (fun stop => c.blank (last stop))

theorem replay (c : Clock cut hit) (h : Core.Walk log n 0 s signals) :
    Core.Walk (expand hit log) (cut n) 0 s signals := by
  have lifted := c.walk h
  rw [c.zero] at lifted
  exact lifted

end Clock
end JobChannel.HTTPS.Agent.Low.Irq
