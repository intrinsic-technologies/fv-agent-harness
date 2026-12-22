import Harness.Proofs.ProcessWorkVisitsScratch
import Harness.Proofs.ProcessWorkOpenStepsSpec
import Harness.Proofs.ProcessToolsVisits
import Harness.Proofs.ProcessDisclosureInputs
import Harness.Proofs.ProcessToolsParent

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open ProcessToolFiles (OpenHistory)
open ProcessDisclosure.Capture (Allocate)

variable {r : KernelRun} {k n h l j : Nat}

namespace Visits

private theorem empty (free : fdCell r j 2 = 0) : Separated r j := by
  intro d small
  change (fdCell r j 2).toNat ≠ _
  rw [free]
  exact Ne.symm (endpoint_ne_zero d small)

private theorem unchanged (eq : fdCell r l 2 = fdCell r h 2)
    (safe : Separated r h) : Separated r l := by
  intro d small
  change (fdCell r l 2).toNat ≠ _
  rw [eq]
  exact safe d small

private theorem flags (parent : ProcessTools.ParentCall r k h) (pipe : nr r.state h = 27) :
    (r.state h).cpu.GPR[6].toNat = 0 := by
  cases parent with
  | pipe _ _ zero => rw [zero]; rfl
  | fork code _ _ _ _ => omega
  | ordinary allowed _ =>
    rw [pipe] at allowed
    exact absurd allowed (by decide)

theorem separated (kernel : Kernel) (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (history : Files.History large r.state k (k+n)) (kept : OpenHistory r k (k+n))
    (steps : ScratchSteps r k n) (create : Allocate r k n)
    (parent : ProcessTools.ParentClasses r k (n-1)) (calls : ScratchCalls r k (n-1))
    (vacant : AllocationVacancy r k (n-1)) :
    ∀ j, k ≤ j → j ≤ k+n → User r.state j 1 → Separated r j := by
  apply ProcessTools.visit_induction kernel cov first (Separated r)
  · intro j lo hi visit
    exact empty (steps.start j lo hi visit 2 (by decide))
  intro h l lo hi step prior
  by_cases call : Call large r.state 1 h
  · have lt := resumedEarlier hi step call
    have cls := parent h lo lt call
    by_cases close : nr r.state h = 5
    · have cell := steps.close h l lo hi step call close 2
      split at cell
      · exact empty cell
      · exact unchanged cell prior
    by_cases openFile : nr r.state h = 4
    · have alloc : nr r.state h ∈ [4,27] := by rw [openFile]; decide
      have free := vacant h lo lt call alloc
      by_cases ok : 0 ≤ (r.state l).cpu.GPR[0].toInt
      · exact allocated cov first calls vacant lo hi step call alloc
          (.inl (openedFile cov history kept lo hi step call openFile free ok))
      exact empty (steps.opened h l lo hi step call openFile free 2 (by decide)
        (fun success => (ok success).elim))
    by_cases pipe : nr r.state h = 27
    · have alloc : nr r.state h ∈ [4,27] := by rw [pipe]; decide
      have free := vacant h lo lt call alloc
      have zero := flags cls pipe
      by_cases fail : (r.state l).cpu.GPR[0].toInt < 0
      · exact empty ((steps.failedPipe h l lo hi step call pipe zero free fail).empty (d := 2) (by decide))
      have ok : 0 ≤ (r.state l).cpu.GPR[0].toInt := by omega
      exact allocated cov first calls vacant lo hi step call alloc
        (.inr (create ⟨h,l⟩ ⟨lo,call,step,hi⟩ ⟨pipe,zero,ok⟩ free))
    have other : nr r.state h ∉ [4,5,23,27,28,29] := by
      have safe := cls.noRebinding
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe ⊢
      omega
    exact unchanged (steps.keep h l lo hi step (fun _ => other) 2) prior
  exact unchanged (steps.keep h l lo hi step (fun issue => (call issue).elim) 2) prior

private theorem noEndpoint {p : Rings.Pipe} {write : Bool} (kernel : Kernel)
    (cov : r.Covered j) (user : User r.state j 1) (safe : Separated r j)
    (fd : (r.state j).cpu.GPR[7].toNat = 2) (d : Fin 32) (small : d.val < 2)
    (idx : 2 * p.val + (if write then 1 else 0) + 1 = Transport.endpoint 1 d.val) :
    ¬ Endpoint r.state 1 j p write := by
  intro ep
  have policy := ((((kernel.confinement.transport r.signals).2 _ _ _ r.boot).2.2 j cov).2.2.2.2.2.1 user.1)
  obtain ⟨slot,active,live,_⟩ := policy.1
  obtain rfl : slot = 1 := Option.some.inj (active.symm.trans user.2)
  obtain ⟨boot,f,o,sel,⟨number,_⟩,kind,pipe⟩ := ep
  have eq : f = 2 := Fin.ext (sel.trans fd)
  subst f
  have topology : Transport.pipeChannelTopology link r.state j := policy.2.2.1
  have row := topology.2 1 2 (.inl live)
  dsimp only at row
  rw [number,Nat.add_sub_cancel,kind,pipe] at row
  obtain ⟨_,_,_,obj,_⟩ := (row (Nat.succ_ne_zero _)).2.2 (by cases write <;> decide) boot
  apply safe d small
  rw [number,obj,← idx]
  cases write <;> rfl

theorem Separated.endpoints (safe : Separated r j) (kernel : Kernel) (cov : r.Covered j)
    (user : User r.state j 1) (fd : (r.state j).cpu.GPR[7].toNat = 2) :
    ¬ Endpoint r.state 1 j (Pipes.index .command) false ∧
    ¬ Endpoint r.state 1 j (Pipes.index .result) true :=
  ⟨noEndpoint kernel cov user safe fd 0 (by decide) (by decide),
   noEndpoint kernel cov user safe fd 1 (by decide) (by decide)⟩

end Visits

theorem scratchIsolatedAt (kernel : Kernel) (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (history : Files.History large r.state k (k+n)) (kept : OpenHistory r k (k+n))
    (steps : ScratchSteps r k n) (create : Allocate r k n)
    (parent : ProcessTools.ParentClasses r k (n-1)) (calls : ScratchCalls r k (n-1))
    (vacant : AllocationVacancy r k (n-1)) (lo : k ≤ j) (hi : j ≤ k+n)
    (user : User r.state j 1) (fd : (r.state j).cpu.GPR[7].toNat = 2) :
    ¬ Endpoint r.state 1 j (Pipes.index .command) false ∧
    ¬ Endpoint r.state 1 j (Pipes.index .result) true :=
  (Visits.separated kernel cov first history kept steps create parent calls vacant j lo hi user).endpoints
    kernel (cov.mono hi) user fd

theorem scratchIsolated (kernel : Kernel) (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (history : Files.History large r.state k (k+n)) (kept : OpenHistory r k (k+n))
    (steps : ScratchSteps r k n) (create : Allocate r k n)
    (parent : ProcessTools.ParentClasses r k (n-1)) (calls : ScratchCalls r k (n-1))
    (vacant : AllocationVacancy r k (n-1)) : ScratchIsolated r k n := by
  intro j lo hi call fd
  exact scratchIsolatedAt kernel cov first history kept steps create parent calls vacant lo
    (Nat.le_of_lt hi) ⟨call.1,call.2.1⟩ fd

end Harness.Proofs.ProcessWorkspace
