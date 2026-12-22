import Kernel.Proofs.NicBarEventSource

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 300000

structure LinkThrough (s : TraceStates) (o : TraceEvents) (i u p h : Nat) : Prop where
  event : EventUp s o u p
  start : i ≤ u
  consumed : p < h
  alive : ∀ k, u < k → EventHistory s o i k → (s k).nic.dev.ctrl.produced ≤ h →
    (s k).nic.dev.ctrl.link = true

variable {s : TraceStates} {o : TraceEvents} {i j k p h u : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}

theorem EventHistory.extend (history : EventHistory (traceWith e sig b) (obsWith e sig b) i k)
    (path : Span e sig (fun _ => EventTrace) k x j y) (actual : traceWith e sig b k = x)
    (cov : CoveredPrefix e sig b k) : EventHistory (traceWith e sig b) (obsWith e sig b) i j := by
  have le := path.fold (fun t _ => k ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le_succ_of_le h)
  refine ⟨Nat.le_trans history.le le,history.initial,?_⟩
  intro t lo hi
  by_cases lt : t < k
  · exact history.step t lo lt
  · exact (path.traced actual cov).2.2 t (by omega) hi

theorem EventUp.start (event : EventUp s o u p) (lo : i ≤ u) :
    LinkThrough s o i u p (p+1) := by
  refine ⟨event,lo,Nat.lt_succ_self _,?_⟩
  intro k lt hist paid
  have lower := (hist.level (k := u+1) (by omega) lt).1
  rw [event.inc] at lower
  exact event.level hist lo lt (by omega) (Nat.le_refl _) (by omega)

theorem EventTrace.source (path : Span e sig (fun _ => EventTrace) i x j y)
    (actual : traceWith e sig b i = x) (cov : CoveredPrefix e sig b i)
    (initial : x.nic.dev.ctrl.produced = 0)
    (used : p < y.nic.dev.ctrl.produced) (room : y.nic.dev.ctrl.produced ≤ p+16)
    (group : ramReadU16 y.cpu.external (eventDst p) = 0)
    (flags : ramReadByte y.cpu.external (eventDst p + 4) = (eventPhase p).toUInt8)
    (bit : ramReadU32 y.cpu.external (eventDst p + 16) &&& 1 = 1) :
    ∃ u, i ≤ u ∧ u < j ∧ LinkThrough (traceWith e sig b) (obsWith e sig b) i u p (p+1) := by
  have history := EventHistory.ofSpan path actual cov initial
  have now := (path.traced actual cov).2.1
  subst y
  obtain ⟨t,lo,hi,event⟩ := history.up used room group flags bit
  exact ⟨t,lo,hi,event.start lo⟩

theorem EventHistory.nonlink (history : EventHistory s o i j)
    (used : h < (s j).nic.dev.ctrl.produced) (room : (s j).nic.dev.ctrl.produced ≤ h+16)
    (group : ramReadU16 (s j).cpu.external (eventDst h) ≠ 0) :
    ∃ t, i ≤ t ∧ t < j ∧ (s t).nic.dev.ctrl.produced = h ∧
      (s (t+1)).nic.dev.ctrl.produced = h+1 ∧
      (s (t+1)).nic.dev.ctrl.link = (s t).nic.dev.ctrl.link := by
  obtain ⟨t,lo,hi,idx,inc,mem⟩ := history.source used room
  subst h
  obtain ⟨_,ev,atSlot,eq⟩ := (history.step t lo hi).fresh inc
  have ne : field ev 0 2 ≠ 0 := by
    intro zero
    exact group (UInt16.toNat_inj.mp ((atSlot.frame mem).group.trans zero))
  exact ⟨t,lo,hi,rfl,inc,by simpa only [eventLink,beq_iff_eq,ne,ite_false] using eq⟩

theorem LinkThrough.nonlink (link : LinkThrough s o i u p h) (history : EventHistory s o i j)
    (used : h < (s j).nic.dev.ctrl.produced) (room : (s j).nic.dev.ctrl.produced ≤ h+16)
    (group : ramReadU16 (s j).cpu.external (eventDst h) ≠ 0) :
    LinkThrough s o i u p (h+1) := by
  obtain ⟨t,lo,hi,idx,inc,same⟩ := history.nonlink used room group
  have before := link.consumed
  have start := link.start
  have old := link.event.index
  refine ⟨link.event,start,by omega,?_⟩
  intro k uk hist paid
  by_cases prior : (s k).nic.dev.ctrl.produced ≤ h
  · exact link.alive k uk hist prior
  have tk : t < k := by
    apply Nat.lt_of_not_ge
    intro kt
    have mono := ((history.shorten lo (by omega)).level (k := k) (by omega) kt).1
    omega
  have ut : u < t := by
    apply Nat.lt_of_not_ge
    intro tu
    have mono := ((hist.shorten start (by omega)).level lo tu).1
    omega
  have pass := link.alive t ut (history.shorten lo (by omega)) (by omega)
  have eq := (hist.level (k := t+1) (by omega) tk).2 (by omega)
  exact eq.symm.trans (same.trans pass)

theorem LinkThrough.sample (link : LinkThrough s o i u p h) (history : EventHistory s o i j)
    (drained : (s j).nic.dev.ctrl.produced = h) :
    p+1 ≤ (s j).nic.dev.ctrl.produced ∧
    ∀ k, u < k → k ≤ j → (s k).nic.dev.ctrl.link = true := by
  refine ⟨by rw [drained]; exact link.consumed,?_⟩
  intro k uk hi
  have lo := Nat.le_trans link.start (Nat.le_of_lt uk)
  exact link.alive k uk (history.shorten lo hi) (drained ▸ (history.level lo hi).1)

end Kernel.Proofs.Direct.NicBar
