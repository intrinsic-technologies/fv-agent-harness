import Harness.Proofs.ProcessWorkOpenSlots
import Harness.Proofs.ProcessWorkOpenStepsSpec
import Harness.Proofs.ProcessToolsVisits
import Kernel.Proofs.ProcessDescriptorsPhysical
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessDescriptors (bound Rebinds)

variable {r : KernelRun} {k n h l j : Nat} {d : Fin 32}

private def Untouched (r : KernelRun) (l j : Nat) (d : Fin 32) : Prop :=
  ∀ m, l ≤ m → m < j → Call large r.state 1 m → nr r.state m = 5 →
    (r.state m).cpu.GPR[7].toNat ≠ d.val

private theorem untouched_before (step : Next r.state 1 h l)
    (later : Untouched r l j d)
    (current : Call large r.state 1 h → nr r.state h = 5 → (r.state h).cpu.GPR[7].toNat ≠ d.val) :
    Untouched r h j d := by
  intro m lo hi call close
  rcases Nat.eq_or_lt_of_le lo with rfl | lt
  · exact current call close
  rcases Nat.lt_or_ge m l with mid | le
  · exact (step.away m lt mid ⟨call.1,call.2.1⟩).elim
  exact later m le hi call close

private theorem occupied (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (calls : ScratchCalls r k n) (lo : k ≤ j) (hi : j < k+n) (issue : Call large r.state 1 j)
    (alloc : nr r.state j ∈ [4,27]) (earlier : AllocationVacancy r k (j-k))
    (d : Fin 32) (small : d.val < 2) (nz : Transport.endpoint 1 d.val ≠ 0) :
    fdCell r j d ≠ 0 := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have user : User r.state j 1 := ⟨issue.1,issue.2.1⟩
  have clean : ∀ t, t < j → Call pin r.state 1 t → pid r.state t 1 = pid r.state j 1 →
      ¬ Rebinds (r.state t) d.val := by
    intro t lt call _
    rw [pin_eq_pinned] at call
    have low : k ≤ t := Nat.le_of_not_lt fun bad => first.2 t bad call.1
    obtain ⟨allowed,close,_⟩ := calls j lo hi issue alloc earlier t low lt call
    unfold nr at allowed close
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    unfold Rebinds
    by_cases closed : (r.state t).cpu.GPR[0].toNat = 5
    · have lower := close closed
      rw [closed]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le small lower)
    intro rebound
    split at rebound <;> first | exact rebound | omega
  obtain ⟨_,_,_,_,_,_,desc,_⟩ :=
    bound (fd := d) boot (cov.mono (Nat.le_of_lt hi)) user nz clean
  intro empty
  have num := desc.1
  change (fdCell r j d).toNat = _ at num
  rw [empty] at num
  exact (Nat.succ_ne_zero _ num.symm)

private theorem vacant (kernel : Kernel) (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (steps : ScratchSteps r k n) (calls : ScratchCalls r k n)
    (opens : OpenClosed r k n) (pipes : PipeClosed r k n)
    (lo : k ≤ j) (hi : j < k+n) (issue : Call large r.state 1 j)
    (alloc : nr r.state j ∈ [4,27]) (earlier : AllocationVacancy r k (j-k))
    (d : Fin 32) (which : d.val ∈ [2,3]) : fdCell r j d = 0 := by
  have user : User r.state j 1 := ⟨issue.1,issue.2.1⟩
  refine ProcessTools.visit_induction kernel cov first
    (fun l => l ≤ j → Untouched r l j d → fdCell r l d = 0) ?_ ?_ j lo
    (Nat.le_of_lt hi) user (Nat.le_refl _) (fun _ a b => by omega)
  · intro l low high init _ _
    exact steps.start l low high init d which
  intro h l low high step prev le untouched
  have lt := Nat.lt_of_lt_of_le step.order le
  have prior := calls j lo hi issue alloc earlier h low lt
  by_cases close : Call large r.state 1 h ∧ nr r.state h = 5
  · rw [steps.close h l low high step close.1 close.2 d]
    split
    · rfl
    rename_i other
    exact prev (Nat.le_of_lt lt) (untouched_before step untouched (fun _ _ => Ne.symm other))
  by_cases opened : Call large r.state 1 h ∧ nr r.state h = 4
  · have free := earlier h low (by omega) opened.1 (by rw [opened.2]; decide)
    apply steps.opened h l low high step opened.1 opened.2 free d which
    intro ok two
    obtain ⟨m,ml,mj,call,num,eq⟩ := opens h l j low le hi opened.1 opened.2 step ok issue alloc
    exact untouched m ml mj call num (eq.trans two.symm)
  by_cases pipe : Call large r.state 1 h ∧ nr r.state h = 27
  · have free := earlier h low (by omega) pipe.1 (by rw [pipe.2]; decide)
    by_cases fail : (r.state l).cpu.GPR[0].toInt < 0
    · exact (steps.failedPipe h l low high step pipe.1 pipe.2
        ((prior pipe.1).2.2 pipe.2) free fail).empty which
    have ok : 0 ≤ (r.state l).cpu.GPR[0].toInt := by omega
    obtain ⟨m,ml,mj,call,num,eq⟩ := pipes h l j low le hi pipe.1 pipe.2 step ok issue alloc free d.val which
    exact (untouched m ml mj call num eq).elim
  have kept : Call large r.state 1 h → nr r.state h ∉ [4,5,23,27,28,29] := by
    intro call
    have safe := (prior call).1
    have h4 : nr r.state h ≠ 4 := fun eq => opened ⟨call,eq⟩
    have h5 : nr r.state h ≠ 5 := fun eq => close ⟨call,eq⟩
    have h27 : nr r.state h ≠ 27 := fun eq => pipe ⟨call,eq⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at safe ⊢
    omega
  rw [steps.keep h l low high step kept d]
  exact prev (Nat.le_of_lt lt) (untouched_before step untouched
    (fun call eq => (close ⟨call,eq⟩).elim))

theorem allocationVacancy (kernel : Kernel) (cov : r.Covered (k+n))
    (first : FirstUser r.state k) (steps : ScratchSteps r k n)
    (calls : ScratchCalls r k n) (opens : OpenClosed r k n) (pipes : PipeClosed r k n) :
    AllocationVacancy r k n := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro lo hi issue alloc
    have earlier : AllocationVacancy r k (j-k) := by
      intro h low high call code
      exact ih h (by omega) low (by omega) call code
    have busy := occupied cov first calls lo hi issue alloc earlier
    have free := vacant kernel cov first steps calls opens pipes lo hi issue alloc earlier
    exact ⟨busy 0 (by decide) (by decide),busy 1 (by decide) (by decide),
      free 2 (by decide),free 3 (by decide)⟩

end Harness.Proofs.ProcessWorkspace
