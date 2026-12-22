import Harness.Proofs.OfflineSpec
import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessWire
import Harness.Proofs.ServiceObservableCases
import Harness.Proofs.Headline.Wire
import Kernel.Spec.Guarantees.ProcessView.Steps

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.Headline.Offline

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Harness.Spec.Runtime (large)
open Harness.Proofs.ServiceObservable
open Kernel.Spec.Machine Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)

attribute [local irreducible] Harness.Spec.Runtime.Run.state ServiceElf.Main.bootKey

structure Silent (r : KernelRun) (a b : Nat) : Prop where
  write : ∀ j, a ≤ j → j < b →
    serviceArrival r j SecureForeign.mbedtls_ssl_write.pc = false
  send : ∀ j, a ≤ j → j < b → Call large r.state 0 j → gpr (r.state j).cpu 0 ≠ 34

variable {r : KernelRun} {a b c j k t : Nat}

theorem Silent.empty : Silent r a a :=
  ⟨fun _ lo hi => by omega, fun _ lo hi => by omega⟩

theorem Silent.join (left : Silent r a b) (right : Silent r b c) : Silent r a c := by
  constructor
  · intro i lo hi
    exact (Nat.lt_or_ge i b).elim (left.write i lo) (fun le => right.write i le hi)
  · intro i lo hi
    exact (Nat.lt_or_ge i b).elim (left.send i lo) (fun le => right.send i le hi)

theorem Silent.away (gap : Away r.state 0 a b)
    (kernel : (r.state (a+1)).cpu.CPL ≠ 3)
    (allowed : Call large r.state 0 a → gpr (r.state a).cpu 0 ≠ 34) :
    Silent r a b := by
  constructor
  · intro i lo hi
    apply Bool.eq_false_iff.mpr
    intro arrival
    obtain ⟨src,dst,_⟩ := arrival_iff.mp arrival
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · exact kernel (serviceUser_iff.mp dst).1
    · exact gap i lt hi (serviceUser_iff.mp src)
  · intro i lo hi call
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · exact allowed call
    · exact (gap i lt hi ⟨call.1,call.2.1⟩).elim

theorem Silent.call (entered : Call large r.state 0 a) (gap : Away r.state 0 a b)
    (number : gpr (r.state a).cpu 0 ≠ 34) : Silent r a b :=
  .away gap (by rw [entered.2.2.1]; decide) (fun _ => number)

theorem Silent.step (user : User r.state (j+1) 0)
    (dest : (r.state (j+1)).cpu.RIP ≠ pcAt SecureForeign.mbedtls_ssl_write.pc) :
    Silent r j (j+1) := by
  constructor
  · intro i lo hi
    obtain rfl : i = j := by omega
    exact Bool.eq_false_iff.mpr (fun h => dest (arrival_iff.mp h).2.2)
  · intro i lo hi call
    obtain rfl : i = j := by omega
    exact absurd (user.1.symm.trans call.2.2.1) (by decide)

theorem Silent.wire (h : Silent r k t) (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered t)
    (boot : ∀ j < k, (r.state j).cpu.CPL ≠ 3) : wire r t = [] := by
  obtain ⟨xs,eq,ordered,_⟩ := ProcessWire.orderedWire kernel cov
  cases xs with
  | nil => exact eq.symm
  | cons x xs =>
    have posted := ordered x List.mem_cons_self
    obtain ⟨lt,call,_,number,_⟩ := posted.request
    have lo := Nat.le_of_not_gt (fun earlier => boot x.issue earlier call.1)
    exact (h.send x.issue lo (Nat.lt_trans lt posted.before) call
      (BitVec.eq_of_toNat_eq number)).elim

theorem ofSilent (kernel : JobChannel.HTTPS.Agent.Kernel)
    (physical : ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed →
    ∀ k t, r.Covered t → k = userStart r t → k < t → FirstUser r.state k →
      ServiceElf.Main.bootKey r k = none → Silent r k t) : OfflineAtCuts := by
  intro r ed images t cov k n absent
  have first := ProcessCut.start r t
  change k ≤ t ∧ (FirstUser r.state k ∨
    (k = t ∧ ∀ j ≤ t, (r.state j).cpu.CPL ≠ 3)) at first
  have boot : ∀ j < k, (r.state j).cpu.CPL ≠ 3 := by
    rcases first.2 with entry | ⟨eq,none⟩
    · exact entry.2
    · exact fun j lt => none j (by omega)
  have h : Silent r k t := by
    rcases Nat.lt_or_eq_of_le first.1 with lt | eq
    · exact physical r ed images k t cov rfl lt
        (first.2.resolve_right (fun h => Nat.ne_of_lt lt h.1)) absent
    · rw [eq]
      exact .empty
  have bound : ∀ i < n, k+i < t := by intro i lt; change i < t-k at lt; omega
  have noWrite := fun i (lt : i < n) => h.write (k+i) (Nat.le_add_right _ _) (bound i lt)
  have noSend := fun i (lt : i < n) => h.send (k+i) (Nat.le_add_right _ _) (bound i lt)
  have none := h.wire kernel cov boot
  exact ⟨offline_authorized absent noWrite noSend, ⟨(no_plaintext noWrite).1,none⟩,
    wireFromTls_of_empty none⟩

end Harness.Proofs.Headline.Offline
