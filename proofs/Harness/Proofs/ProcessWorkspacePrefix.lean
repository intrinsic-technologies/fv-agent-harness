import Harness.Proofs.ProcessWorkspacePrefixSpec
import Harness.Proofs.ProcessWorkspaceRelease
import Harness.Proofs.ProcessWorkOpenSlots
import Kernel.Proofs.ProcessFilesOpenResult
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Runtime
open JobChannel.HTTPS.Agent JobChannel.Harness
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessFiles (openTwo FreeTwo)

variable {r : KernelRun} {k n : Nat}

theorem openTwo_of_earlier (cov : r.Covered (k+n))
    (prior : AllocationVacancy r k (n-1)) : OpenTwo r k n := by
  intro j lo hi call code t le applied ok
  have strict : j+1 < t := by
    have order := applied.order
    apply Nat.lt_of_not_ge
    intro early
    have eq : t = j+1 := by omega
    have pc := applied.pc
    rw [eq,call.2.2.2.1] at pc
    exact (by decide : (0x207070 : BitVec 64) ≠ 0x200cae) pc
  have pair := prior j lo (by omega) call (by unfold nr; rw [code]; decide)
  have free : FreeTwo (r.state j).cpu.external 1 := ⟨pair.1,pair.2.1,pair.2.2.1⟩
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have issued : Call pin r.state 1 j := by rw [pin_eq_pinned]; exact call
  have number : (r.state j).cpu.GPR[0].toNat = 4 := by rw [code]; rfl
  exact congrArg BitVec.toNat (openTwo boot (cov.mono le) issued number free applied ok).1

theorem allocation_induction
    (step : ForPrefix AllocationVacancy) : AfterStart AllocationVacancy := by
  intro r ed pinned k n first cov
  induction n with
  | zero =>
    intro j lo hi
    omega
  | succ n ih =>
    have prior := ih (cov.mono (by omega))
    exact step r ed pinned k (n+1) first cov prior (openTwo_of_earlier cov prior)

theorem prefix_complete (vacant : AfterStart AllocationVacancy)
    {P : KernelRun → Nat → Nat → Prop} (p : ForPrefix P) : AfterStart P := by
  intro r ed pinned k n first cov
  have prior := vacant r ed pinned k (n-1) first (cov.mono (by omega))
  exact p r ed pinned k n first cov prior (openTwo_of_earlier cov prior)

theorem Direct.closed (direct : Direct r k n)
    (history : Files.History large r.state k (k+n))
    (ordinary : OpenNotRun r k n) (pipes : PipeRun r k n) : OpenClosed r k n :=
  openClosed history (betweenOpens ordinary direct.startup direct.rejected
    direct.listing direct.read direct.write direct.stat direct.chmod direct.rename)
    ordinary pipes

theorem allocations
    (history : AfterStart fun r k n => Files.History large r.state k (k+n))
    (ordinary : ForPrefix OpenNotRun) (pipes : ForPrefix PipeRun)
    (direct : ForPrefix Direct) (released : ForPrefix PipeClosed)
    (physical : ForPrefix fun r k n =>
      OpenClosed r k n → PipeClosed r k n → AllocationVacancy r k n) :
    AfterStart AllocationVacancy := by
  apply allocation_induction
  intro r ed pinned k n first cov prior two
  have all := direct r ed pinned k n first cov prior two
  exact physical r ed pinned k n first cov prior two
    (all.closed (history r ed pinned k n first cov)
      (ordinary r ed pinned k n first cov prior two)
      (pipes r ed pinned k n first cov prior two))
    (released r ed pinned k n first cov prior two)

end Harness.Proofs.ProcessWorkspace
