import Harness.Proofs.Guarantees.FileHistoryProtectionSpec
import Kernel.Proofs.FileHistoryRead
import Kernel.Proofs.ProcessOutside

namespace Harness.Proofs.Headline

open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.FileHistory Kernel.Proofs.Direct.ProcessFiles
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO Harness.Spec.Runtime
open JobChannel.HTTPS.Agent
open ProcessToolFiles

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {r : KernelRun} {k n : Nat}

private theorem boot (r : KernelRun) : Booted pin r.world r.env r.initial := by
  rw [pin_eq_pinned]
  exact r.boot

private theorem physicalReads (returns : ReadReturns) (cov : r.Covered (k+n)) :
    PhysicalReads r k n := by
  intro j p o u _ hi entry read file regular
  have call : Call pin r.state p j := by
    rw [pin_eq_pinned]
    exact entry
  have num : nr r.state j = 0 := congrArg BitVec.toNat read
  obtain ⟨key,fs,_⟩ := userStep (boot r) (cov.mono (Nat.le_of_lt hi)) entry.1
  have other : u ≠ KernelRamfs.INO_HOST_KEY := by
    intro eq
    subst u
    exact noKeyFile key o regular file.2.2
  have done : ∀ t ≤ k+n, Files.Applied r.state j t →
      (r.state t).cpu.GPR[0].toInt ≥ 0 → ReadBytes r j t p o u := by
    intro t bound app ok
    obtain ⟨count,copied⟩ := readDispatch (boot r) (cov.mono bound) call num file app ok
    refine ⟨regular,count,?_⟩
    intro d hd
    have pos : Files.offset (fsRam r j) o + d < Files.size (fsRam r j) u := by
      have lt := Nat.lt_of_lt_of_le hd (Nat.le_trans (Nat.le_of_eq count) (Nat.min_le_right _ _))
      change d < Files.size (fsRam r j) u - Files.offset (fsRam r j) o at lt
      omega
    refine ⟨noAlias (boot r).1 key fs other _ pos,?_⟩
    have cell := copied d (by
      rw [List.length_ofFn]
      exact hd)
    simp only [List.getElem_ofFn] at cell
    exact cell
  refine ⟨other,done,?_⟩
  intro l bound next
  obtain ⟨t,lt,app,rax,saved⟩ := returns (boot r) (cov.mono bound) call num file next
  refine ⟨⟨t,lt,app,rax⟩,?_⟩
  intro ok
  change (r.state l).cpu.GPR[0] = (r.state t).cpu.GPR[0] at rax
  rw [rax] at ok
  exact resumed_bytes (done t (Nat.le_trans (Nat.le_of_lt lt) bound) app ok) rax saved

private theorem isolated (returns : ReadReturns) (cov : r.Covered (k+n))
    (outside : FilesOutsideWorkUnchanged r k n) : HostSecretIsolated r k n := by
  refine ⟨intact (boot r) cov,?_,physicalReads returns cov⟩
  intro start
  obtain ⟨path,generation,owner,mode,contents,_⟩ :=
    keyAtUser (boot r) (cov.mono (show k ≤ k+n by omega)) start
  refine key_at_cut outside path ⟨generation,owner,mode⟩ contents ?_ ?_
  · intro user
    exact noKeyFile (userStep (boot r) cov user).1
  · intro user
    exact (userStep (boot r) cov user).2.2

theorem fileProtectionAtCuts
    (tail : ∀ {w e sig b}, Booted pin w e b →
      Kernel.Proofs.Direct.ProcessSwitch.AnswerReturns w e sig b)
    (updates : OutsideUpdates) : FileProtectionAtCuts := by
  intro r t cov
  have cut := ProcessCut.covered cov
  obtain ⟨le,first | ⟨eq,early⟩⟩ := ProcessCut.start r t
  · have all := outside_prefix pin_eq_pinned cut first
      (fun m h => updates (boot r) cov _ m first (by omega))
    have atEnd := all _ (Nat.le_refl _)
    exact ⟨child_confinement (pinned.confinement.transport r.signals) cut
      (isolated (readReturns tail) cut atEnd) all,atEnd⟩
  · exact (before_user pinned.confinement.confinement.protectedFiles cov
      (early _ (Nat.le_of_eq eq))).2.2.2

end Harness.Proofs.Headline
