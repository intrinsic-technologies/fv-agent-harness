import Harness.Proofs.ProcessWorkPathsManifestRow

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main.ManifestTrace
open ToolsEffects
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Workspace (Request Choices)
open Harness.Spec.Headline
open _root_.Harness.Proofs
open ProcessWorkspace (Matches Row rows Startup)

variable {qs : List Request} {i : Nat} {v : BitVec 32} {op : FileOp} {e : Entry}
    {code : BitVec 64} {r : KernelRun} {k n : Nat}

private def addRow (i : Nat) (first : List Workspace.Attempt × Bool)
    (later : List Request × Bool) : List Request × Bool :=
  (first.1.map (.setup i) ++ later.1, first.2 && later.2)

private def runRows : List Entry → Nat → FileOp → (Nat → Choices) → List Request × Bool
  | [], _, _, _ => ([], true)
  | e :: es, i, op, s =>
    addRow i (pending e (s 0) op) (runRows es (i+1) .opening (fun j => s (j+1)))

private def remaining (i : Nat) (op : FileOp) (s : Nat → Choices) :=
  runRows (manifest.drop i) i op s

private def put (c : Choices) (s : Nat → Choices) : Nat → Choices
  | 0 => c
  | j+1 => s j

private theorem atEntry (row : manifest[i]? = some e) (op : FileOp) (s : Nat → Choices) :
    remaining i op s = addRow i (pending e (s 0) op)
      (remaining (i+1) .opening (fun j => s (j+1))) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp row
  unfold remaining
  rw [List.drop_eq_getElem_cons lt, eq, runRows]

private theorem withinFile {next : FileOp} (row : manifest[i]? = some e)
    (valid : op.valid e code) (bound : op.inRange e) (move : op.after e code = .inr next)
    (s : Nat → Choices) :
    ∃ prior, remaining i op prior =
      (.setup i (op.attempt e code) :: (remaining i next s).1, (remaining i next s).2) := by
  obtain ⟨c, before⟩ := step row valid bound (s 0)
  rw [move, following] at before
  refine ⟨put c (fun j => s (j+1)), ?_⟩
  rw [atEntry row op, atEntry row next, put, before]
  rfl

private theorem nextFile {ok : Bool} (row : manifest[i]? = some e)
    (valid : op.valid e code) (bound : op.inRange e) (move : op.after e code = .inl ok)
    (s : Nat → Choices) :
    ∃ prior, remaining i op prior =
      (.setup i (op.attempt e code) :: (remaining (i+1) .opening s).1,
       ok && (remaining (i+1) .opening s).2) := by
  obtain ⟨c, before⟩ := step row valid bound (s 0)
  rw [move, following] at before
  refine ⟨put c s, ?_⟩
  rw [atEntry row op, put, before]
  rfl

private theorem extend (h : ManifestTrace qs i v op) (s : Nat → Choices) :
    ∃ setup : Nat → Choices,
      qs ++ (remaining i op s).1 =
        Workspace.startup { files := ProcessWorkspace.files, setup := setup } ∧
      (v ≠ 0 → (remaining i op s).2 = true →
        ProcessWorkspace.files.zipIdx.all (fun x => Workspace.installed x.1 (setup x.2)) = true) := by
  induction h generalizing s with
  | mkdir => exact ⟨s, rfl, fun _ ok => ok⟩
  | more _ row valid bound move ih =>
    obtain ⟨prior, eq⟩ := withinFile row valid bound move s
    obtain ⟨setup, requests, good⟩ := ih prior
    rw [eq] at requests good
    exact ⟨setup, by rw [List.append_assoc]; exact requests, good⟩
  | @done qs i v op e code ok _ row valid bound move ih =>
    obtain ⟨prior, eq⟩ := nextFile row valid bound move s
    obtain ⟨setup, requests, good⟩ := ih prior
    rw [eq] at requests good
    refine ⟨setup, by rw [List.append_assoc]; exact requests, ?_⟩
    intro flag tail
    cases ok with
    | false => exact (flag rfl).elim
    | true => exact good flag tail

theorem realize (h : ManifestTrace qs i v op) :
    ∃ setup : Nat → Choices,
      qs <+: Workspace.startup { files := ProcessWorkspace.files, setup := setup } ∧
      (i = 4 → v ≠ 0 →
        qs = Workspace.startup { files := ProcessWorkspace.files, setup := setup } ∧
        ProcessWorkspace.files.zipIdx.all (fun x => Workspace.installed x.1 (setup x.2)) = true) := by
  obtain ⟨setup, eq, good⟩ := extend h (fun _ => {})
  refine ⟨setup, ⟨_, eq⟩, ?_⟩
  rintro rfl flag
  have stop : remaining 4 op (fun _ => {}) = ([], true) := rfl
  rw [stop, List.append_nil] at eq
  exact ⟨eq, good flag rfl⟩

private theorem addSuffix {xs : List Row} {tail : List Request} {full : Prop}
    (matched : Matches r k n True xs qs) (ends : full → tail = []) :
    Matches r k n full xs (qs ++ tail) := by
  induction matched with
  | nil done => rw [done trivial]; exact .nil ends
  | cons row _ ih => exact .cons row ih

theorem startup (h : ManifestTrace qs i v op)
    (receipts : Matches r k (k+n) True (rows r k n 0) qs)
    (full : ToolIO.frames r k n ≠ [] → i = 4 ∧ v ≠ 0) : Startup r k n := by
  obtain ⟨setup, ⟨tail, eq⟩, done⟩ := h.realize
  refine ⟨setup, ?_, fun seen => (done (full seen).1 (full seen).2).2⟩
  rw [← eq]
  refine addSuffix receipts ?_
  intro seen
  have all := (done (full seen).1 (full seen).2).1
  exact List.append_cancel_left (eq.trans (all.symm.trans (List.append_nil qs).symm))

end JobChannel.HTTPS.Agent.ProcessTools.Main.ManifestTrace
