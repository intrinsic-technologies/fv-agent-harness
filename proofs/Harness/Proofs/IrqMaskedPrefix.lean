import Harness.Proofs.IrqMaskedClock

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low.Irq
open X86 X86.Machine Kernel.Spec Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Harness.Spec.Runtime X86Proofs
open JobChannel.HTTPS.Agent.Device IrqTransport IrqMasked

variable {r : JobChannel.HTTPS.Agent.KernelRun} {start n : Nat}

theorem ready_at_prefix (o : ScheduledKernel r)
    (noNmi : (r.state start).cpu.Current_Event ≠ .NMI_Event)
    (signals : ∀ j < n, r.signals (start+j) ≠ some .nmi)
    (covered : r.Covered (start+n)) : NoUrgentEvent (r.state (start+n)).cpu := by
  induction n with
  | zero =>
    rcases o.kind covered with none|irq|nmi
    · exact .inl none
    · exact .inr irq
    · exact (noNmi nmi).elim
  | succ i ih =>
    have prev : r.Covered (start+i) := covered.mono (Nat.le_succ _)
    have ready := raised (ih (fun j hj => signals j (Nat.lt_succ_of_lt hj)) prev)
      (signals i (Nat.lt_succ_self _))
    have poll : Deferred r.env (before r (start+i)) := deferred_masked ready (raised_mask (o.masked prev))
    change NoUrgentEvent (r.state (start+i+1)).cpu
    unfold NoUrgentEvent
    rw [traceEvent poll]
    exact ready

theorem masked_prefix (o : ScheduledKernel r) (c : IrqClock r start)
    (noNmi : (r.state start).cpu.Current_Event ≠ .NMI_Event)
    (signals : ∀ j ≤ n, r.signals (start+j) ≠ some .nmi)
    (covered : r.Covered (start+n)) :
    c.cut n = start+n ∧ c.hit n = start+n ∧
      (timeline c).MaskedAt n ∧
      CpuAgreement r.env ((timeline c).state n) (before r (start+n)) := by
  have cov (j : Nat) (hj : j ≤ n) : r.Covered (start+j) :=
    covered.mono (Nat.add_le_add_left hj _)
  have ready (j : Nat) (hj : j ≤ n) : NoUrgentEvent (r.state (start+j)).cpu :=
    ready_at_prefix o noNmi (fun k hk => signals k (Nat.le_trans (Nat.le_of_lt hk) hj)) (cov j hj)
  have idx (j : Nat) (hj : j ≤ n) : c.cut j = start+j ∧ c.hit j = start+j := by
    induction j with
    | zero =>
      have burst := c.burst 0
      rw [c.first] at burst
      exact ⟨c.first,noBurst o (ready 0 hj) (signals 0 hj) burst⟩
    | succ j ih =>
      have cut : c.cut (j+1) = start+(j+1) := (c.succ j).trans
        (congrArg Nat.succ (ih (Nat.le_trans (Nat.le_succ _) hj)).2)
      have burst := c.burst (j+1)
      rw [cut] at burst
      exact ⟨cut,noBurst o (ready _ hj) (signals _ hj) burst⟩
  have reach (j : Nat) (hj : j ≤ n) : NoUrgentEvent (r.state (c.hit j)).cpu :=
    (idx j hj).2.symm ▸ ready j hj
  have sig (j : Nat) (hj : j ≤ n) : r.signals (c.hit j) ≠ some .nmi :=
    (idx j hj).2.symm ▸ signals j hj
  have mask (j : Nat) (hj : j ≤ n) : interruptFlag (r.state (c.hit j)).cpu = 0#1 :=
    (idx j hj).2.symm ▸ o.masked (cov j hj)
  have same := (timeline c).maskedThrough o (fun j => j ≤ n)
    (fun j hj => Nat.le_trans (Nat.le_succ j) hj)
    (fun j hj => (idx j hj).2.trans (idx j hj).1.symm)
    reach sig mask (fun j hj => by
      change r.Covered (c.hit j)
      rw [(idx j hj).2]
      exact cov j hj) n (Nat.le_refl _)
  obtain ⟨cut,hit⟩ := idx n (Nat.le_refl _)
  refine ⟨cut,hit,same,?_⟩
  obtain ⟨v,eq⟩ := same.injected (sig n (Nat.le_refl _))
  change before r (c.hit n) = _ at eq
  rw [hit] at eq
  have dst : Deferred r.env (before r (start+n)) :=
    deferred_masked (raised (ready n (Nat.le_refl _)) (signals n (Nat.le_refl _)))
      (raised_mask (o.masked covered))
  rw [eq] at dst ⊢
  exact CpuAgreement.pending (s := (timeline c).state n) r.boot.2.1 v
    (same.deferred (mask n (Nat.le_refl _))) dst

theorem hit_maskable_only (o : ScheduledKernel r) (c : IrqClock r start)
    (noNmi : (r.state start).cpu.Current_Event ≠ .NMI_Event)
    (signals : ∀ k ≥ start, r.signals k ≠ some .nmi) (i : Nat) : c.hit i = c.cut i := by
  have collapse {k l : Nat} (lo : start ≤ k) (b : NmiBurst r k l) : l = k := by
    cases b with
    | nil => rfl
    | cons pair rest =>
      have ready : NoUrgentEvent (r.state k).cpu := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
        exact ready_at_prefix o noNmi (fun t _ => signals (start+t) (Nat.le_add_right _ _))
          (pair.first.covered.mono (Nat.le_succ _))
      exact noBurst o ready (signals k lo) (.cons pair rest)
  exact collapse (Nat.le_trans (Nat.le_add_right _ _) (c.cofinal i)) (c.burst i)

theorem compatible_masked_until_gap (o : ScheduledKernel r) (c : IrqClock r start)
    (noNmi : (r.state start).cpu.Current_Event ≠ .NMI_Event)
    (signals : ∀ k ≥ start, r.signals k ≠ some .nmi)
    (_quiet : ∀ k ≥ start, ¬ r.Covered k → r.signals k = none) : Compatible c := by
  have hit := hit_maskable_only o c noNmi signals
  have cut (j : Nat) : c.cut j = start+j := by
    induction j with
    | zero => exact c.first
    | succ j ih => rw [c.succ,hit,ih,Nat.add_assoc]
  have idx (j : Nat) : (timeline c).hit j = start+j := (hit j).trans (cut j)
  intro i cov _ _ _
  rw [idx] at cov ⊢
  exact (masked_prefix o c noNmi (fun j _ => signals _ (Nat.le_add_right start j)) cov).2.2.2

end JobChannel.HTTPS.Agent.Low.Irq
