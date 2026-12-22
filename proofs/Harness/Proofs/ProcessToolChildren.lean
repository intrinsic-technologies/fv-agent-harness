import Harness.Spec.Tools.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
open Harness.Spec.Headline JobChannel.HTTPS.Agent

variable {r : KernelRun} {k n j d : Nat} {p : Fin 16}

theorem host_payload (integrity : ProtectedFileIntegrity Spec.Runtime.large)
    (cov : r.Covered j) (pa : BitVec 64) (hit : r.world.inPayload 3 pa) :
    X86.Machine.PhysicalMemory.read (fsRam r j) pa =
      X86.Machine.PhysicalMemory.read r.initial.cpu.external pa :=
  integrity r.world r.env r.signals r.initial r.boot 3
    (Kernel.Spec.World.hostKey_is_protected r.boot.1) j pa cov hit

theorem host_before_user (integrity : ProtectedFileIntegrity Spec.Runtime.large)
    (cov : r.Covered j) (early : (r.state j).cpu.CPL ≠ 3) :
    HostSecretIsolated r j 0 := by
  refine ⟨host_payload integrity cov, fun user => False.elim (early user), ?_⟩
  intro t _ _ _ lower upper
  exact False.elim (Nat.not_lt_of_le lower upper)

theorem outside_refl (r : KernelRun) (j : Nat) : FilesOutsideWorkUnchanged r j 0 := by
  simp [FilesOutsideWorkUnchanged]

theorem outside_interval (lower : k ≤ j) (upper : j+d ≤ k+n)
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m) :
    FilesOutsideWorkUnchanged r j d := by
  simp only [FilesOutsideWorkUnchanged] at outside ⊢
  intro path away u
  have left := outside (j-k) (by omega) path away u
  have right := outside (j+d-k) (by omega) path away u
  rw [Nat.add_sub_of_le lower] at left
  rw [Nat.add_sub_of_le (show k ≤ j+d by omega)] at right
  refine ⟨right.1.trans left.1.symm, ?_⟩
  intro present
  have start := left.1.mp present
  obtain ⟨g, m, o, c⟩ := left.2 start
  obtain ⟨g', m', o', c'⟩ := right.2 start
  exact ⟨g'.trans g.symm, m'.trans m.symm, o'.trans o.symm, c'.trans c.symm⟩

private theorem nonzero (child : 3 ≤ p.val) : p ≠ 0 := by
  intro zero
  subst p
  exact (by decide : ¬ 3 ≤ (0 : Fin 16).val) child

theorem child_net (transport : NetworkTransportIsolation Spec.Runtime.large r.signals)
    (cov : r.Covered j) (child : 3 ≤ p.val) (user : User r.state j p) :
    Transport.procField link (r.state j) p link.procNetCapOff = 0 := by
  have h := ((transport.2 _ _ _ r.boot).2.2 j cov).2.2.2.2.2.1 user.1
  obtain ⟨i, active, live, _⟩ := h.1
  have eq : i = p := Option.some.inj (active.symm.trans user.2)
  subst i
  exact Classical.byContradiction fun net =>
    nonzero child ((h.2.2.2 p (.inl live)).2 net).1

theorem child_denied (transport : NetworkTransportIsolation Spec.Runtime.large r.signals)
    (cov : r.Covered (k+n)) (upper : j < k+n) (child : 3 ≤ p.val)
    (entry : Transport.entered Spec.Runtime.large r.state j p)
    (raw : (r.state j).cpu.GPR[0] = 34 ∨ (r.state j).cpu.GPR[0] = 35)
    (l : Nat) (bounded : l ≤ k+n) (next : Next r.state p j l) :
    (r.state l).cpu.GPR[0] = 0xffffffffffffffff := by
  have h := (transport.2 _ _ _ r.boot).2.2 j (cov.mono (Nat.le_of_lt upper))
  have denial := (h.2.2.2.2.2.2.2 (cov.mono upper)).2.2.2.2.1
  have other : ¬ Transport.service link r.state j := fun service =>
    nonzero child (Option.some.inj (entry.2.1.symm.trans service.2.1))
  exact denial p entry other (.inl raw) l next.order (cov.mono bounded)
    next.stop.1 next.stop.2 next.same
    (fun t lo hi user active => next.away t lo hi ⟨user, active⟩)

theorem child_confinement (transport : NetworkTransportIsolation Spec.Runtime.large r.signals)
    (cov : r.Covered (k+n)) (host : HostSecretIsolated r k n)
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m) :
    ChildConfinement r k n := by
  refine ⟨host, fun _ _ _ hi child user => child_net transport (cov.mono hi) child user, ?_⟩
  intro h i lo hi child entry
  exact ⟨child_denied transport cov hi child entry, fun _ bound _ => outside_interval lo bound outside⟩

end Harness.Proofs.ProcessToolFiles
