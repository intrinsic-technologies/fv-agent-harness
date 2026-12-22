import Harness.Proofs.ProcessToolFiles

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.PageTable
open Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.KernelRamfs (block pool)
open Files (Description Inode)

variable {r : KernelRun} {j t l : Nat} {p : Fin 16} {o : Description} {u : Inode}

theorem file_unique {x : PlatformState} {fd : Nat} {o' : Description} {u' : Inode}
    (h : Files.File x p fd o u) (h' : Files.File x p fd o' u') :
    o = o' ∧ u = u' := by
  obtain ⟨⟨f, hf, first⟩, _, obj⟩ := h
  obtain ⟨⟨g, hg, second⟩, _, obj'⟩ := h'
  have fg : f = g := Fin.ext (hf.trans hg.symm)
  subst g
  have same : o = o' := Fin.ext (Nat.add_right_cancel (first.1.symm.trans second.1))
  subst o'
  exact ⟨rfl, Fin.ext (obj.symm.trans obj')⟩

theorem read_bytes
    (file : Files.File (r.state j) p (r.state j).cpu.GPR[7].toNat o u)
    (regular : KernelRamfs.kind (fsRam r j) o = 1)
    (safe : ∀ pos < Files.size (fsRam r j) u,
      let page := block (fsRam r j) u (pos/4096)
      page ≠ 0 → ¬ r.world.inPayload 3 (pool (page-1) (pos%4096)))
    (read : Files.Read (r.state j) (r.state t) p (r.state j).cpu.GPR[7].toNat
      (r.state j).cpu.GPR[6].toNat (r.state j).cpu.GPR[2].toNat (r.state t).cpu.GPR[0].toNat) :
    ReadBytes r j t p o u := by
  obtain ⟨o', u', file', _, _, _, count, _, copied⟩ := read
  obtain ⟨rfl, rfl⟩ := file_unique file file'
  refine ⟨regular, count, ?_⟩
  intro d hd
  have bound := Nat.lt_of_lt_of_le hd (Nat.le_trans (Nat.le_of_eq count) (Nat.min_le_right _ _))
  have pos : Files.offset (fsRam r j) o + d < Files.size (fsRam r j) u := by
    change d < Files.size (fsRam r j) u - Files.offset (fsRam r j) o at bound
    omega
  refine ⟨safe _ pos, ?_⟩
  have cell := copied d (by simpa only [List.length_ofFn] using hd)
  simp only [List.getElem_ofFn] at cell
  exact cell

theorem resumed_bytes (read : ReadBytes r j t p o u)
    (result : (r.state l).cpu.GPR[0] = (r.state t).cpu.GPR[0])
    (saved : Unchanged p (r.state t) (r.state l)) :
    ReadBytes r j l p o u := by
  unfold ReadBytes at *
  dsimp only at read ⊢
  rw [result]
  refine ⟨read.1, read.2.1, ?_⟩
  intro d hd
  obtain ⟨aliasFree, w, pa, mapped, value⟩ := read.2.2 d hd
  refine ⟨aliasFree, w, pa, (saved.mappings _ _ _).mp mapped, ?_⟩
  exact (saved.bytes pa (userByteAddress_in_slot mapped) (fun impossible => impossible)).trans value

theorem physical_reads {k n : Nat}
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (privateFile : ∀ j, k ≤ j → j < k+n → (r.state j).cpu.CPL = 3 →
      ∀ o, KernelRamfs.kind (fsRam r j) o = 1 → KernelRamfs.obj (fsRam r j) o ≠ 2)
    (noAlias : ∀ j, k ≤ j → j < k+n → (r.state j).cpu.CPL = 3 →
      ∀ u : Inode, u ≠ 2 → ∀ pos < Files.size (fsRam r j) u,
        let page := block (fsRam r j) u (pos/4096)
        page ≠ 0 → ¬ r.world.inPayload 3 (pool (page-1) (pos%4096))) :
    PhysicalReads r k n := by
  intro j p o u lo hi entry read file regular
  have other : u ≠ KernelRamfs.INO_HOST_KEY := by
    intro eq
    subst u
    exact privateFile j lo hi entry.1 o regular file.2.2
  have number : Files.Number (r.state j) p := by
    refine .inr ⟨?_, o, u, file⟩
    rw [read]
    decide
  have done : ∀ t ≤ k+n, Files.Applied r.state j t →
      (r.state t).cpu.GPR[0].toInt ≥ 0 → ReadBytes r j t p o u := by
    intro t bound applied nonneg
    have result := (files.applied p j t lo bound entry number applied).result.resolve_left
      (Int.not_lt.mpr nonneg)
    unfold Files.Success at result
    rw [read] at result
    exact read_bytes file regular (noAlias j lo hi entry.1 u other) result
  refine ⟨other, done, ?_⟩
  intro l bound next
  obtain ⟨t, lt, applied, result, saved⟩ := files.returned p j l lo bound entry number next
  refine ⟨⟨t, lt, applied, result⟩, ?_⟩
  intro success
  rw [result] at success
  exact resumed_bytes (done t (Nat.le_trans (Nat.le_of_lt lt) bound) applied success) result saved

end Harness.Proofs.ProcessToolFiles
