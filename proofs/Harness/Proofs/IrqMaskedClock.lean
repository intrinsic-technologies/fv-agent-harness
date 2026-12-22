import Harness.Proofs.IrqMaskedEvent

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low.Irq
open X86 X86.Machine Kernel.Spec Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Harness.Spec.Runtime X86Proofs
open JobChannel.HTTPS.Agent.Device IrqTransport IrqMasked

variable {r : JobChannel.HTTPS.Agent.KernelRun} {start i : Nat}

namespace Timeline

private theorem refresh_self (cfg : Ena.Config) (m : Ram) : refresh cfg m m = m := by
  apply Std.ExtHashMap.ext_getElem?
  intro x
  rw [refresh_at,ite_self]

theorem sample_actual (c : Timeline r) (i : Nat)
    (eq : c.cpu i = (r.state (c.hit i)).cpu) : c.state i = r.state (c.hit i) := by
  unfold state sample
  rw [eq]
  dsimp only
  rw [refresh_self]

theorem sample_retired (c : Timeline r) (o : ScheduledKernel r) (i : Nat)
    (cov : r.Covered (c.hit i))
    (idx : c.hit (i+1) = c.hit i + 1)
    (v : IrqTransport.Event) (a : RamState)
    (step : (processor r.env (c.state i)).1 = some (.next a))
    (actual : (processor r.env (before r (c.hit i))).1 = some (.next (pendingCpu v a))) :
    r.state (c.hit (i+1)) = IrqTransport.pending v (c.state (i+1)) := by
  have ram : refresh (Boot.card r.world.deviceMac) a.external
      (r.state (c.hit i+1)).cpu.external = (r.state (c.hit i+1)).cpu.external := by
    apply Std.ExtHashMap.ext_getElem?
    intro x
    rw [refresh_at]
    split
    · rfl
    · exact (JobChannel.HTTPS.Agent.Device.outside o.booted cov
        (r := r) (n := c.hit i) (x := x) (v := pendingCpu v a) actual (by assumption)).symm
  have eq := afterCpu (r := r) (j := c.hit i) (u := pendingCpu v a) actual
  unfold state sample
  rw [c.advance i a step,idx]
  dsimp only
  rw [ram]
  refine congrArg (fun t : RamState => {r.state (c.hit i+1) with cpu := t}) ?_
  change (r.state (c.hit i+1)).cpu = _
  rw [eq]
  rfl

private theorem ready_next {s : PlatformState} {a : RamState} {log : List Uart.Write}
    (ready : NoUrgentEvent s.cpu) (src : Deferred r.env s)
    (step : processor r.env s = (some (.next a),log)) :
    NoUrgentEvent a := by
  let v := (s.cpu.Current_Event,s.cpu.Interrupt_Vector)
  have same : processor r.env s = (some (.next (pendingCpu v a)),log) :=
    processor_pending (s := s) (a := a) (log := log) r.boot.2.1 v src src step
  have eq : a = pendingCpu v a := StepResult.next.inj
    (Option.some.inj (congrArg Prod.fst (step.symm.trans same)))
  have ev : a.Current_Event = s.cpu.Current_Event := congrArg (fun t => t.Current_Event) eq
  unfold NoUrgentEvent
  rw [ev]
  exact ready

structure MaskedAt (c : Timeline r) (i : Nat) : Prop where
  ready : NoUrgentEvent (c.state i).cpu
  boundary : ∃ v, r.state (c.hit i) = IrqTransport.pending v (c.state i)

theorem MaskedAt.injected {c : Timeline r} (h : c.MaskedAt i)
    (signal : r.signals (c.hit i) ≠ some .nmi) :
    ∃ v, before r (c.hit i) = IrqTransport.pending v (c.state i) := by
  obtain ⟨v,eq⟩ := h.boundary
  rw [before_eq,eq]
  rcases hs : r.signals (c.hit i) with _|(_|vec)
  · exact ⟨v,rfl⟩
  · exact (signal hs).elim
  · exact ⟨(.Interrupt_Event,vec.val),rfl⟩

theorem MaskedAt.deferred {c : Timeline r} (h : c.MaskedAt i)
    (mask : interruptFlag (r.state (c.hit i)).cpu = 0#1) : Deferred r.env (c.state i) := by
  obtain ⟨v,eq⟩ := h.boundary
  rw [eq] at mask
  exact deferred_masked h.ready mask

theorem maskedThrough (c : Timeline r) (o : ScheduledKernel r)
    (good : Nat → Prop) (down : ∀ i, good (i+1) → good i)
    (hit : ∀ i, good i → c.hit i = c.cut i)
    (ready : ∀ i, good i → NoUrgentEvent (r.state (c.hit i)).cpu)
    (signals : ∀ i, good i → r.signals (c.hit i) ≠ some .nmi)
    (mask : ∀ i, good i → interruptFlag (r.state (c.hit i)).cpu = 0#1)
    (cov : ∀ i, good i → r.Covered (c.hit i))
    (i : Nat) (valid : good i) : c.MaskedAt i := by
  have direct (i : Nat) (v : good i) (eq : c.cpu i = (r.state (c.cut i)).cpu) : c.MaskedAt i := by
    have same := c.sample_actual i (by rw [hit i v,eq])
    constructor
    · rw [same]; exact ready i v
    · rw [same]
      exact ⟨((r.state (c.hit i)).cpu.Current_Event,(r.state (c.hit i)).cpu.Interrupt_Vector),rfl⟩
  induction i with
  | zero =>
    by_cases cov : r.Covered (c.cut 0)
    · refine ⟨Or.inl (c.initial_clear cov),?_⟩
      let b := r.state (c.hit 0)
      refine ⟨(b.cpu.Current_Event,b.cpu.Interrupt_Vector),?_⟩
      unfold b state sample
      rw [cpu,hit 0 valid]
      dsimp only
      rw [refresh_self]
      rfl
    · apply direct 0 valid
      rw [cpu,c.initial_gap cov]
  | succ i ih =>
    have vprev := down i valid
    have prev := ih vprev
    by_cases success : ∃ a, (processor r.env (c.state i)).1 = some (.next a)
    · obtain ⟨a,step⟩ := success
      have run : processor r.env (c.state i) =
          (some (.next a),(processor r.env (c.state i)).2) := Prod.ext step rfl
      have src := prev.deferred (mask i vprev)
      obtain ⟨v,eq⟩ := prev.injected (signals i vprev)
      have dst : Deferred r.env (before r (c.hit i)) :=
        deferred_masked (raised (ready i vprev) (signals i vprev)) (raised_mask (mask i vprev))
      have actual : processor r.env (before r (c.hit i)) =
          (some (.next (pendingCpu v a)),(processor r.env (c.state i)).2) := by
        rw [eq] at dst ⊢
        exact processor_pending (s := c.state i) (a := a) (log := (processor r.env (c.state i)).2) r.boot.2.1 v src dst run
      refine ⟨?_,v,c.sample_retired o i (cov i vprev) ((hit _ valid).trans (c.succ i)) v a step
        (congrArg Prod.fst actual)⟩
      unfold state sample
      rw [c.advance i a step]
      exact ready_next (r := r) (s := c.state i) (a := a) (log := (processor r.env (c.state i)).2) prev.ready src run
    · apply direct _ valid
      rw [cpu]
      change (match (processor r.env (c.state i)).1 with
        | some (.next t) => t
        | _ => (r.state (c.cut (i+1))).cpu) = _
      split
      · rename_i t h; exact (success ⟨t,h⟩).elim
      · rfl

end Timeline

theorem maskedBootReady (r : JobChannel.HTTPS.Agent.KernelRun) : NoUrgentEvent (r.state 0).cpu := by
  have initial {w : InitialWorld} {a : KernelArtifact} {e : PlatformEnv} {b : PlatformState} {m : Ram}
      (h : bootStateWithRam a w e m = some b) :
      NoUrgentEvent b.cpu := by
    unfold bootStateWithRam at h
    split at h
    · contradiction
    split at h
    · contradiction
    cases h
    change (if w.bootHandoff.interruptPending then X86.Helpers.Asynchronous_Event_Type.Interrupt_Event
      else .No_Event) = .No_Event ∨
      (if w.bootHandoff.interruptPending then X86.Helpers.Asynchronous_Event_Type.Interrupt_Event
      else .No_Event) = .Interrupt_Event
    split
    · exact .inr rfl
    · exact .inl rfl
  exact initial (w := r.world) (a := large) (e := r.env) (b := r.initial) (m := Boot.backing r.world.layout r.world.bootHandoff.byte) r.boot.2.2

end JobChannel.HTTPS.Agent.Low.Irq
