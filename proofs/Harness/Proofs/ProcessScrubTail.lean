import Harness.Proofs.ProcessScrubEntry
import Harness.Proofs.ProcessScrubRead
import Harness.Spec.Platform.Schedule
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchServiceBytes

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Runtime (large)
open JobChannel.HTTPS.Agent
open Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Call Away output)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open X86.Machine (PhysicalMemory)

private theorem suspendedStep (kernel : JobChannel.HTTPS.Agent.Kernel)
    {r : KernelRun} {i j t : Nat} (cov : r.Covered t)
    (start : User r.state i 0) (away : Away r.state 0 i t) (ij : i < j) (jt : j < t)
    {x : BitVec 64} (region : (c6iMetalLayout.slotRange 0).contains x) :
    PhysicalMemory.read (r.state (j+1)).cpu.external x =
      PhysicalMemory.read (r.state j).cpu.external x ∨
    Call large r.state 0 i := by
  have isolation := kernel.confinement.transport r.signals
  have before := (isolation.2 _ _ _ r.boot).2.2 j (cov.mono (Nat.le_of_lt jt))
  have classified := before.2.2.2.2.2.2.1 ⟨i,Nat.le_of_lt ij,start.1⟩
  rcases classified with ⟨svc,run⟩ | ⟨q,_,issue⟩ | retry | ⟨_,protectedStep⟩
  · exact (away j ij jt ⟨run,svc.2.1⟩).elim
  · obtain ⟨qj,call,_,_,during⟩ := issue
    have eq : q = i := by
      rcases Nat.lt_trichotomy q i with earlier | eq | later
      · have ring := (during i earlier (Nat.le_of_lt ij)).1
        exact False.elim ((by decide : (3 : Int) ≠ 0) (start.1.symm.trans ring))
      · exact eq
      · exact (away q later (Nat.lt_trans qj jt) ⟨call.1,call.2.1⟩).elim
    exact .inr (eq ▸ call)
  · obtain ⟨_,q,d,qd,dj,call,_,_,_,_,pending,_⟩ := retry
    have eq : q = i := by
      rcases Nat.lt_trichotomy q i with earlier | eq | later
      · exact (pending i earlier (Nat.le_of_lt ij) start.1 start.2).elim
      · exact eq
      · exact (away q later (by omega) ⟨call.1,call.2.1⟩).elim
    exact .inr (eq ▸ call)
  · have edge := Device.scheduled kernel r j (cov.mono jt)
    have keep := (protectedStep (cov.mono jt)).2.1 _ _ edge x region
    left
    refine keep.trans ?_
    change PhysicalMemory.read (Device.before r j).cpu.external x =
      PhysicalMemory.read (r.state j).cpu.external x
    rw [Device.before_eq]
    rcases r.signals j with _ | (_ | _) <;> rfl

theorem Issued.changed (issued : Issued) (kernel : JobChannel.HTTPS.Agent.Kernel) :
    AtVisits fun r k t =>
      ∀ i, k ≤ i → i < t → User r.state i 0 → ¬ User r.state (i+1) 0 →
        Away r.state 0 i t → Allowed r i → ∀ x, (c6iMetalLayout.slotRange 0).contains x →
        (Call large r.state 0 i → ¬ output (r.state i) 0 x) →
        PhysicalMemory.read (r.state t).cpu.external x ≠
          PhysicalMemory.read (r.state i).cpu.external x →
        ¬ Call large r.state 0 i ∧
          Kernel.Proofs.Direct.ProcessBoundary.Fault r.world r.env r.signals r.initial i 0 ∧
          PhysicalMemory.read (r.state (i+1)).cpu.external x ≠
            PhysicalMemory.read (r.state i).cpu.external x := by
  intro r ed pinned k t first kt cov lib i ki it start left away allowed x region clean diff
  obtain ⟨_,atIssue⟩ := issued r ed pinned k t first kt cov lib i ki it start
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have byte (j : Nat) (ij : i < j) (jt : j < t) :
      PhysicalMemory.read (r.state (j+1)).cpu.external x =
        PhysicalMemory.read (r.state j).cpu.external x := by
    rcases suspendedStep kernel cov start away ij jt region with same | call
    · exact same
    obtain ⟨s,pre,dst⟩ := atIssue call
    have short : Away r.state 0 i (j+1) :=
      fun m im mj => away m im (Nat.lt_of_lt_of_le mj jt)
    have applyByte := Kernel.Proofs.Direct.ProcessSwitch.serviceStep (x := x) boot
      (cov.mono jt) first ki ij start short
    rw [pin_eq_pinned] at applyByte
    exact applyByte call region (clean call) (allowed call) (dst.readMapped pre)
  have tail (m : Nat) (lo : i+1 ≤ m) (hi : m ≤ t) :
      PhysicalMemory.read (r.state m).cpu.external x =
        PhysicalMemory.read (r.state (i+1)).cpu.external x := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le lo with eq | lt
      · rw [eq]
      · exact (byte m (by omega) hi).trans (ih (by omega) (by omega))
  have changed := fun same => diff ((tail t it (Nat.le_refl _)).trans same)
  rcases departureFrameOrFault boot (cov.mono it) start left with same | ⟨missed,fault⟩
  · exact (changed (same x region)).elim
  · rw [pin_eq_pinned] at missed
    exact ⟨missed,fault,changed⟩

end Harness.Proofs.ProcessScrub
