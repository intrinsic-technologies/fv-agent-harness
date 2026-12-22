import Harness.Proofs.ProcessScrubSteps
import Harness.Proofs.ServiceObservable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio (Projection)
open X86.Machine (PhysicalMemory)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {a j : Nat} {s u v w : SlotCPU}

theorem sampledPrivate (before : Projection s v) (after : Projection u w)
    (keep : Code.PreservesPrivate v w) : Code.PreservesPrivate s u :=
  fun x secret => (after.bytes x).trans ((keep x secret).trans (before.bytes x).symm)

theorem AccessStore.changed (store : AccessStore r a j) (x : Word)
    (diff : PhysicalMemory.read (slotCpu r (j+1)).external x ≠
      PhysicalMemory.read (slotCpu r j).external x) :
    (dstAddr.toNat ≤ x.toNat ∧ x.toNat < dstEnd) ∧ Wiping r a j := by
  obtain ⟨i,ai,ij,arr,entry,s,u,start,target,before,after,n,lt,put⟩ := store
  refine ⟨?_,i,ai,ij,arr,(start.regs 7 (by decide)).trans target⟩
  have addr : (bump access n).toNat = 0x100de79a4 + n := by
    change n < 1036 at lt
    rw [bump,BitVec.toNat_add_of_lt]
    · change 0x100de79a4 + (BitVec.ofNat 64 n).toNat = _
      rw [BitVec.toNat_ofNat]
      omega
    · change 0x100de79a4 + (BitVec.ofNat 64 n).toNat < _
      rw [BitVec.toNat_ofNat]
      omega
  apply Classical.byContradiction
  intro miss
  change ¬ (0x100de79a4 ≤ x.toNat ∧ x.toNat < 0x100de7db0) at miss
  change n < 1036 at lt
  exact diff ((after.bytes x).trans
    ((put.change.other x (by omega)).trans (before.bytes x).symm))

private theorem lastVisit (start : serviceUser r (a+1) = true) (aj : a < j) :
    ∃ i, a < i ∧ i ≤ j ∧ serviceUser r i = true ∧
      ∀ l, i < l → l ≤ j → serviceUser r l = false := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases seen : serviceUser r (j+1) with
    | true => exact ⟨j+1,aj,Nat.le_refl _,seen,fun _ lo hi => False.elim (by omega)⟩
    | false =>
      have prev : a < j := by
        by_cases eq : a = j
        · subst j
          rw [start] at seen
          contradiction
        omega
      obtain ⟨i,ai,ij,here,away⟩ := ih prev
      refine ⟨i,ai,Nat.le_trans ij (Nat.le_succ _),here,?_⟩
      intro l il hi
      rcases Nat.eq_or_lt_of_le hi with rfl | lt
      · exact seen
      · exact away l il (Nat.le_of_lt_succ lt)

theorem footprints (ordinary : UserWrites) (gaps : GapWrites) : Footprints := by
  intro r ed pin k t first kt cov lib a ka atCut entry j aj jt x secret diff
  have gap := gaps r ed pin k t first kt cov lib a ka atCut entry
  obtain ⟨i,ai,ij,here,away⟩ := lastVisit (ServiceObservable.arrival_iff.mp entry).2.1 aj
  rcases Nat.eq_or_lt_of_le ij with eq | earlier
  · subst j
    cases next : serviceUser r (i+1) with
    | false =>
      exact False.elim (diff (gap i (i+1) ai (Nat.lt_succ_self _) jt here next
        (fun _ lo hi => False.elim (by omega)) x secret))
    | true =>
      rcases ordinary r ed pin k t first kt cov lib a ka atCut entry i ai jt here next with
        store | ⟨v,w,before,after,safe⟩
      · exact store.changed x diff
      · exact False.elim (diff (sampledPrivate before after safe x secret))
  · have next := away (i+1) (Nat.lt_succ_self _) earlier
    have prev := gap i j ai earlier (Nat.le_of_lt jt) here next
      (fun l il lj => away l il (Nat.le_of_lt lj))
    have now := gap i (j+1) ai (by omega) jt here next
      (fun l il lj => away l il (Nat.le_of_lt_succ lj))
    exact False.elim (diff ((now x secret).trans (prev x secret).symm))

end Harness.Proofs.ProcessScrub
