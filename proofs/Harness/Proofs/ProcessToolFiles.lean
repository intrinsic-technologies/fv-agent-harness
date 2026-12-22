import Harness.Spec.Tools.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent
open JobChannel.Harness.Workspace (Op Attempt Request)

variable {r : KernelRun} {k n j : Nat} {p : Fin 16}

theorem arguments_number {x : PlatformState} {op : Op} (h : Arguments x p op) :
    Files.Number x p := by
  obtain ⟨hnr, args⟩ := h
  unfold Files.Number
  rw [hnr]
  cases op with
  | read fd _ =>
    obtain ⟨fdEq, ⟨o, u, file, _⟩, _⟩ := args
    exact .inr ⟨by simp [KernelRamfs.nr], o, u, fdEq.symm ▸ file⟩
  | write fd _ _ =>
    obtain ⟨fdEq, ⟨o, u, file, _⟩, _⟩ := args
    exact .inr ⟨by simp [KernelRamfs.nr], o, u, fdEq.symm ▸ file⟩
  | close fd =>
    obtain ⟨fdEq, ⟨o, u, file, _⟩⟩ := args
    exact .inr ⟨by simp [KernelRamfs.nr], o, u, fdEq.symm ▸ file⟩
  | dup | seek | unlink => exact False.elim args
  | _ => exact .inl (by simp [KernelRamfs.nr])

theorem issued_number {q : Request} (h : Issued r k j p q) :
    Files.Number (r.state j) p := by
  cases q with
  | setup _ a => exact arguments_number (op := a.op) h.2.2
  | direct _ a => exact arguments_number (op := a.op) h.2.2
  | _ => exact False.elim h

def Reported (r : KernelRun) (j stop : Nat) (a : Attempt) : Prop :=
  ∀ t ≤ stop, Files.Applied r.state j t →
    KernelRamfs.ResultAt (r.state t).cpu.GPR[0].toNat a ∧
    ((a.op matches .exec ..) → (a.ok = true ↔ (r.state t).cpu.GPR[0] = 0))

theorem outcome {a : Attempt} {q : Request}
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (lower : k ≤ j) (entry : Transport.entered Spec.Runtime.large r.state j p)
    (issued : Issued r k j p q) (reported : Reported r j (k+n) a) :
    Outcome r j (k+n) p a := by
  have number := issued_number issued
  constructor
  · intro t bounded applied
    obtain ⟨result, exec⟩ := reported t bounded applied
    refine ⟨result, ?_, exec⟩
    intro success
    exact (files.applied p j t lower bounded entry number applied).result.resolve_left
      (Int.not_lt.mpr success)
  · intro l bounded next
    obtain ⟨t, before, applied, result, _⟩ := files.returned p j l lower bounded entry number next
    exact ⟨t, before, applied, .inr result⟩

theorem mem_fileCalls :
    (j,p) ∈ fileCalls r k n ↔ k ≤ j ∧ j < k+n ∧
      Transport.entered Spec.Runtime.large r.state j p ∧ ToolsImage r k j p ∧
      FileNumber (r.state j) p := by
  classical
  unfold fileCalls
  constructor
  · intro member
    obtain ⟨d, hd, chosen⟩ := List.mem_filterMap.mp member
    have bound := List.mem_range.mp hd
    obtain ⟨i, _, hit⟩ := Option.bind_eq_some_iff.mp chosen
    split at hit
    · rename_i ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨by omega, by omega, ok⟩
    · contradiction
  · rintro ⟨lower, upper, ok⟩
    refine List.mem_filterMap.mpr ⟨j-k, List.mem_range.mpr (by omega), ?_⟩
    have active := ok.1.2.1
    unfold Transport.active at active
    dsimp only
    rw [Nat.add_sub_of_le lower, active]
    simp [ok]

end Harness.Proofs.ProcessToolFiles
