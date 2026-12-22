import Harness.Proofs.ProcessToolsWorkPath

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessWorkspace

open Kernel.Spec.Platform Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Guarantees.ProcessView.Files
open Harness.Spec.Headline JobChannel.HTTPS.Agent JobChannel.Harness
open JobChannel (Bytes)

private theorem splitParts {xs : List Bytes} (clean : ∀ x ∈ xs, 47 ∉ x)
    {head : Bytes} (good : 47 ∉ head) :
    (head ++ xs.flatMap fun x => 47 :: x).splitOn 47 = head :: xs := by
  induction xs generalizing head with
  | nil =>
    rw [List.flatMap_nil, List.append_nil, List.splitOn_eq_singleton good]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.cons_append, List.splitOn_append_cons_self_of_not_mem good,
      ih (head := x) (fun y mem => clean y (.tail _ mem)) (clean x (.head _))]

private theorem foldParts {xs : List Bytes}
    (good : ∀ x ∈ xs, x ≠ [] ∧ x ≠ [46] ∧ x ≠ [46,46]) (base : Files.Path) :
    (xs.foldl (fun acc part =>
      if part = [] ∨ part = [46] then acc
      else if part = [46,46] then acc.tail else part :: acc) base).reverse =
        base.reverse ++ xs := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne, dot, parent⟩ := good x (.head _)
    rw [List.foldl_cons, ite_eq_right (not_or.mpr ⟨ne, dot⟩), ite_eq_right parent,
      ih (base := x :: base) (fun y mem => good y (.tail _ mem)), List.reverse_cons,
      List.append_assoc, List.singleton_append]

theorem normalizedWork {tool : Tool} {path : Tools.Path} (ok : Tools.UnderWork tool path) :
    normalized [] path.bytes = Workspace.work path := by
  have parts := (Tools.canonical ok).2.2.2
  have split : path.bytes.splitOn 47 = [] :: literal "work" :: path.parts := by
    change (([] : Bytes) ++ 47 :: (literal "work" ++
      path.parts.flatMap fun x => 47 :: x)).splitOn 47 = _
    rw [List.splitOn_append_cons_self_of_not_mem (by decide : (47 : UInt8) ∉ []),
      splitParts (xs := path.parts) (fun x mem => (parts x mem).2.2.2.1)
        (head := literal "work") (by decide)]
  have good : ∀ x ∈ path.parts, x ≠ [] ∧ x ≠ [46] ∧ x ≠ [46,46] := by
    intro x mem
    obtain ⟨pos, _, _, _, dot, parent⟩ := parts x mem
    exact ⟨List.length_pos_iff.mp pos, dot, parent⟩
  rw [normalized, split]
  exact foldParts good [literal "work"]

theorem mappedPath {x : PlatformState} {p : Fin 16} {v : Nat}
    {tool : Tool} {path : Tools.Path} (ok : Tools.UnderWork tool path)
    (bytes : BytesAt x p v (path.bytes ++ [0])) :
    PathAt x p v (Workspace.work path) := by
  have head : path.bytes.head? = some 47 := by rfl
  have clean : (0 : UInt8) ∉ path.bytes := by
    rw [Tools.Path.bytes, List.mem_append]
    rintro (base | tail)
    · exact (by decide : (0 : UInt8) ∉ literal "/work") base
    obtain ⟨part, mem, byte⟩ := List.mem_flatMap.mp tail
    have txt := ((Tools.canonical ok).2.2.2 part mem).2.2.1
    simp [text] at txt
    exact (List.mem_cons.mp byte).elim (by decide) txt.1
  refine ⟨path.bytes, ?_, Nat.lt_succ_of_le ok.1, clean, bytes, ?_⟩
  · intro empty
    rw [empty] at head
    contradiction
  · rw [ite_eq_left head]
    exact (normalizedWork ok).symm

theorem mappedWorkPath {x : PlatformState} {p : Fin 16} {v : Nat}
    {tool : Tool} {path : Tools.Path}
    (workDir : AtPath x.cpu.external [literal "work"] KernelRamfs.INO_WORK)
    (ok : Tools.UnderWork tool path) (bytes : BytesAt x p v (path.bytes ++ [0])) :
    ToolIO.WorkPath x p v (Workspace.work path) :=
  ProcessTools.authorized_path workDir ok.2.2 (mappedPath ok bytes)

end Harness.Proofs.ProcessWorkspace
