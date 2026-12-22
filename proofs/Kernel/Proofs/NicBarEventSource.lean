import Kernel.Proofs.NicBarEventTrace

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 300000

structure EventHistory (s : TraceStates) (o : TraceEvents) (i j : Nat) : Prop where
  le : i ≤ j
  initial : (s i).nic.dev.ctrl.produced = 0
  step : ∀ k, i ≤ k → k < j → EventTrace (s k) (s (k+1)) (o k)

structure EventUp (s : TraceStates) (o : TraceEvents) (u p : Nat) : Prop where
  index : (s u).nic.dev.ctrl.produced = p
  inc : (s (u+1)).nic.dev.ctrl.produced = p+1
  link : (s (u+1)).nic.dev.ctrl.link = true
  journal : (Dma.aenqWrites (o u).deviceJournal).map (fun w => w.addr.toNat) = Dma.aenqAddresses p
  group : ramReadU16 (s (u+1)).cpu.external (eventDst p) = 0
  flags : ramReadByte (s (u+1)).cpu.external (eventDst p + 4) = (eventPhase p).toUInt8
  bit : ramReadU32 (s (u+1)).cpu.external (eventDst p + 16) &&& 1 = 1

variable {s : TraceStates} {o : TraceEvents} {i j k p u : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}

theorem EventHistory.ofSpan (path : Span e sig (fun _ => EventTrace) i x j y)
    (actual : traceWith e sig b i = x) (cov : CoveredPrefix e sig b i)
    (initial : x.nic.dev.ctrl.produced = 0) :
    EventHistory (traceWith e sig b) (obsWith e sig b) i j :=
  ⟨path.fold (fun t _ => i ≤ t) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le_succ_of_le h),
    by rw [actual,initial],(path.traced actual cov).2.2⟩

theorem EventHistory.shorten (history : EventHistory s o i j) (lo : i ≤ k) (hi : k ≤ j) :
    EventHistory s o i k :=
  ⟨lo,history.initial,fun t a b => history.step t a (Nat.lt_of_lt_of_le b hi)⟩

theorem EventHistory.level (history : EventHistory s o i j) (lo : i ≤ k) (hi : k ≤ j) :
    (s k).nic.dev.ctrl.produced ≤ (s j).nic.dev.ctrl.produced ∧
      ((s k).nic.dev.ctrl.produced = (s j).nic.dev.ctrl.produced →
       (s k).nic.dev.ctrl.link = (s j).nic.dev.ctrl.link) := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hi with h|rfl
    · have step := history.step j (by omega) (Nat.lt_succ_self _)
      obtain ⟨prev,link⟩ := ih (history.shorten (by omega) (Nat.le_succ _)) (by omega)
      have inc := step.bounds.1
      exact ⟨Nat.le_trans prev inc,fun eq => (link (by omega)).trans (step.steady (by omega)).1.symm⟩
    · exact ⟨Nat.le_refl _,fun _ => rfl⟩

theorem EventHistory.source (history : EventHistory s o i j)
    (used : p < (s j).nic.dev.ctrl.produced) (room : (s j).nic.dev.ctrl.produced ≤ p+16) :
    ∃ u, i ≤ u ∧ u < j ∧ (s u).nic.dev.ctrl.produced = p ∧
      (s (u+1)).nic.dev.ctrl.produced = p+1 ∧
      Frame (eventSlot p) (s (u+1)).cpu.external (s j).cpu.external := by
  induction j with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero history.le
    subst i
    rw [history.initial] at used
    omega
  | succ j ih =>
    have lo : i ≤ j := by
      have bound := history.le
      have ne : i ≠ j+1 := by
        rintro rfl
        rw [history.initial] at used
        omega
      omega
    have step := history.step j lo (Nat.lt_succ_self _)
    obtain ⟨a,b⟩ := step.bounds
    by_cases old : p < (s j).nic.dev.ctrl.produced
    · obtain ⟨u,beg,last,prev,next,mem⟩ :=
        ih (history.shorten lo (Nat.le_succ _)) old (by omega)
      exact ⟨u,beg,Nat.lt_succ_of_lt last,prev,next,mem.trans (step.saved old room)⟩
    · exact ⟨j,lo,Nat.lt_succ_self _,by omega,by omega,Frame.refl _⟩

theorem EventHistory.up (history : EventHistory s o i j)
    (used : p < (s j).nic.dev.ctrl.produced) (room : (s j).nic.dev.ctrl.produced ≤ p+16)
    (group : ramReadU16 (s j).cpu.external (eventDst p) = 0)
    (flags : ramReadByte (s j).cpu.external (eventDst p + 4) = (eventPhase p).toUInt8)
    (bit : ramReadU32 (s j).cpu.external (eventDst p + 16) &&& 1 = 1) :
    ∃ u, i ≤ u ∧ u < j ∧ EventUp s o u p := by
  obtain ⟨t,lo,hi,idx,inc,mem⟩ := history.source used room
  subst p
  obtain ⟨link,log,g,f,d⟩ := (history.step t lo hi).observed inc mem group flags bit
  exact ⟨t,lo,hi,rfl,inc,link,log,g,f,d⟩

theorem EventUp.level (event : EventUp s o u p) (history : EventHistory s o i j)
    (start : i ≤ u) (last : u < j) (lo : i ≤ k) (hi : k ≤ j)
    (same : (s k).nic.dev.ctrl.produced = p+1) : (s k).nic.dev.ctrl.link = true := by
  have lt : u < k := by
    apply Nat.lt_of_not_ge
    intro h
    have le := ((history.shorten start (by omega)).level lo (by omega)).1
    have idx := event.index
    omega
  exact ((history.shorten lo hi).level (k := u+1) (by omega) lt).2
    (event.inc.trans same.symm) |>.symm.trans event.link

end Kernel.Proofs.Direct.NicBar
