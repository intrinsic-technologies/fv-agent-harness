import Harness.Proofs.ProcessWorkspaceSpec

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline JobChannel.Harness JobChannel.HTTPS.Agent
open Workspace (Attempt Choices File Name Op Request Scenario)

inductive NextClose : List Attempt → Prop
  | hit {a : Attempt} {xs : List Attempt} : a.op = Op.close 2 → NextClose (a :: xs)
  | skip {a : Attempt} {xs : List Attempt} : KernelRamfs.nr a.op ≠ 4 → NextClose xs → NextClose (a :: xs)

inductive Balanced : List Attempt → Prop
  | nil : Balanced []
  | cons {a : Attempt} {xs : List Attempt} : (KernelRamfs.nr a.op = 4 → a.ok = true → NextClose xs) →
      Balanced xs → Balanced (a :: xs)

variable {xs ys : List Attempt}

theorem NextClose.append (h : NextClose xs) : NextClose (xs ++ ys) := by
  induction h with
  | hit eq => exact .hit eq
  | skip no _ ih => exact .skip no ih

theorem Balanced.append (h : Balanced xs) (tail : Balanced ys) : Balanced (xs ++ ys) := by
  induction h with
  | nil => exact tail
  | cons step _ ih => exact .cons (fun op ok => (step op ok).append) ih

private def Plain (xs : List Attempt) : Prop :=
  ∀ a ∈ xs, KernelRamfs.nr a.op ≠ 4

private theorem Plain.balanced (h : Plain xs) : Balanced xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (fun op _ => (h a (.head _) op).elim)
      (ih fun b mem => h b (.tail _ mem))

private theorem Plain.thenClose (h : Plain xs) (ok : Bool) :
    NextClose (xs ++ [⟨.close 2,ok⟩]) := by
  induction xs with
  | nil => exact .hit rfl
  | cons a xs ih =>
    exact .skip (h a (.head _)) (ih fun b mem => h b (.tail _ mem))

private theorem balanced_open (path : Name) (flags : Workspace.Flags) (mode : Nat)
    (c : Choices) (h : Plain xs) :
    Balanced (⟨.openFile 2 path flags mode,c.opened⟩ ::
      if c.opened then xs ++ [⟨.close 2,c.closed⟩] else []) := by
  split
  · exact .cons (fun _ _ => h.thenClose c.closed)
      (h.balanced.append (.cons (fun eq _ => ((by decide : (5 : Nat) ≠ 4) eq).elim) .nil))
  · rename_i no
    exact .cons (fun _ ok => (no ok).elim) .nil

private theorem plain_writes (b : JobChannel.Bytes) (ns : List Nat) :
    Plain (Workspace.writeFull b ns).1 := by
  induction ns generalizing b with
  | nil =>
    rw [Workspace.writeFull]
    split <;> simp [Plain,KernelRamfs.nr]
  | cons x ns ih =>
    rw [Workspace.writeFull]
    split
    · simp [Plain]
    split
    · simp only [Plain,List.forall_mem_cons]
      exact ⟨by change (1 : Nat) ≠ 4; decide,ih (b.drop x)⟩
    · simp [Plain,KernelRamfs.nr]

private theorem plain_parents (base parts : Name) : Plain (Workspace.parents base parts) := by
  induction parts generalizing base with
  | nil => simp [Workspace.parents,Plain]
  | cons a parts ih =>
    cases parts with
    | nil => simp [Workspace.parents,Plain]
    | cons y ys =>
      rw [Workspace.parents]
      exact List.forall_mem_cons.mpr ⟨by change (12 : Nat) ≠ 4; decide,ih (base ++ [a])⟩

private theorem balanced_install (f : File) (c : Choices) :
    Balanced (Workspace.install f c) := by
  unfold Workspace.install
  apply Balanced.append
  · exact (plain_parents _ _).balanced.append
      (balanced_open (Workspace.work f.path) Workspace.replaceFlags f.mode c
        (plain_writes f.data c.chunks))
  · apply Plain.balanced
    split <;> simp [Plain,KernelRamfs.nr]

private theorem project (xs : List Attempt) (tag : Attempt → Request)
    (ok : ∀ a, (tag a).attempt = some a) :
    (xs.map tag).filterMap Request.attempt = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.filterMap_cons_some (ok a),ih]

theorem balanced_startup (s : Scenario) :
    Balanced ((Workspace.startup s).filterMap Request.attempt) := by
  unfold Workspace.startup
  generalize s.files.zipIdx = fs
  induction fs with
  | nil => exact .nil
  | cons x fs ih =>
    rw [List.flatMap_cons,List.filterMap_append,project _ (Request.setup x.2) (fun _ => rfl)]
    exact (balanced_install _ _).append ih

private theorem balanced_browse (path : Name) (op : Op) (c : Choices)
    (no : KernelRamfs.nr op ≠ 4) : Balanced (Workspace.browse path op c) := by
  unfold Workspace.browse
  apply balanced_open path {} 0 c
  intro a mem
  rcases List.mem_append.mp mem with head | tail
  · have eq := (List.mem_replicate.mp head).2
    subst a
    exact no
  · split at tail
    · contradiction
    · obtain rfl := List.mem_singleton.mp tail
      exact no

theorem balanced_direct (i : Nat) (a : Tools.Action) (c : Choices) :
    Balanced (((Workspace.invoke a c).map (.direct i)).filterMap Request.attempt) := by
  rw [project _ (Request.direct i) (fun _ => rfl)]
  cases tool : a.tool <;> simp only [Workspace.invoke,tool]
  · exact balanced_browse _ (.listDir 2) c (by decide)
  · exact balanced_browse _ (.read 2 8192) c (by decide)
  · exact balanced_open (Workspace.work a.first) Workspace.replaceFlags 420 c
      (plain_writes a.value c.chunks)
  · apply Plain.balanced
    simp [Plain,KernelRamfs.nr]
  · apply Plain.balanced
    intro x mem
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem
    change (10 : Nat) ≠ 4
    decide
  · apply Plain.balanced
    intro x mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    change (15 : Nat) ≠ 4
    decide
  · apply Plain.balanced
    split
    · split <;> simp [Plain,KernelRamfs.nr]
    · simp [Plain]

end Harness.Proofs.ProcessWorkspace
