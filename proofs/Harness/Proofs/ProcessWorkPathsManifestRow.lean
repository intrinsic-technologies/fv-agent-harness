import Harness.Proofs.ProcessWorkPathsManifestTrace

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main.ManifestTrace
open ToolsEffects
open JobChannel.Controller (word)
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Workspace (Attempt Choices writeFull)

variable {i off : Nat} {e : Entry} {op : FileOp} {code : BitVec 64}

def prepend (a : Attempt) (r : List Attempt × Bool) : List Attempt × Bool :=
  (a :: r.1, r.2)

private def closePart (e : Entry) (c : Choices) (written : Bool) : List Attempt × Bool :=
  (⟨.close 2, c.closed⟩ ::
    if written && c.closed then [⟨.chmod (Workspace.work e.path) e.mode, c.success⟩] else [],
   written && c.closed && c.success)

private def writePart (e : Entry) (c : Choices) (w : List Attempt × Bool) :
    List Attempt × Bool :=
  let tail := closePart e c w.2
  (w.1 ++ tail.1, tail.2)

def pending (e : Entry) (c : Choices) : FileOp → List Attempt × Bool
  | .opening =>
    (Workspace.replace (Workspace.work e.path) e.mode e.file.data c ++
      if c.opened && (writeFull e.file.data c.chunks).2 && c.closed then
        [⟨.chmod (Workspace.work e.path) e.mode, c.success⟩] else [],
     Workspace.installed e.file c)
  | .writing off => writePart e c (writeFull (e.file.data.drop off) c.chunks)
  | .closing prev => closePart e c (!prev.msb)
  | .mode => ([⟨.chmod (Workspace.work e.path) e.mode, c.success⟩], c.success)

def following (e : Entry) (c : Choices) : Sum Bool FileOp → List Attempt × Bool
  | .inl ok => ([], ok)
  | .inr next => pending e c next

private theorem sizeSign (row : manifest[i]? = some e) : (word e.size).msb = false := by
  have mem := List.mem_of_getElem? row
  simp only [manifest, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

private theorem emptyWrite (chunks : List Nat) : writeFull [] chunks = ([], true) := by
  cases chunks <;> rfl

private theorem writeStep (row : manifest[i]? = some e)
    (valid : (FileOp.writing off).valid e code)
    (bound : (FileOp.writing off).inRange e) (c : Choices) :
    ∃ prior, pending e prior (.writing off) =
      prepend ((FileOp.writing off).attempt e code)
        (following e c ((FileOp.writing off).after e code)) := by
  have len : e.file.data.length = e.size := by
    simp only [Entry.file, List.length_map, List.length_range]
  have nonempty : ¬(e.file.data.drop off).isEmpty = true := by
    rw [List.isEmpty_iff_length_eq_zero, List.length_drop, len]
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt bound)
  cases sign : code.msb with
  | true =>
    refine ⟨{c with chunks := []}, ?_⟩
    rw [pending, FileOp.attempt, FileOp.after, sign]
    change writePart e {c with chunks := []} (writeFull (e.file.data.drop off) []) =
      prepend _ (closePart e c (!code.msb))
    rw [writeFull, ite_eq_right nonempty, sign]
    rfl
  | false =>
    have allowed := valid.2 sign
    have step : writeFull (e.file.data.drop off) (code.toNat :: c.chunks) =
        prepend ⟨.write 2 (e.file.data.drop off) code.toNat, true⟩
          (writeFull (e.file.data.drop (off + code.toNat)) c.chunks) := by
      rw [writeFull, ite_eq_right nonempty, ite_eq_left allowed, List.drop_drop]
      rfl
    refine ⟨{c with chunks := code.toNat :: c.chunks}, ?_⟩
    rw [pending, FileOp.attempt, FileOp.after, sign, step]
    by_cases done : off + code.toNat = e.size
    · rw [ite_eq_left done, done, List.drop_of_length_le (Nat.le_of_eq len), emptyWrite]
      change _ = prepend _ (closePart e c (!(word e.size).msb))
      rw [sizeSign row]
      rfl
    · rw [ite_eq_right done]
      rfl

theorem step (row : manifest[i]? = some e) (valid : op.valid e code)
    (bound : op.inRange e) (c : Choices) :
    ∃ prior, pending e prior op =
      prepend (op.attempt e code) (following e c (op.after e code)) := by
  cases op with
  | opening =>
    refine ⟨{c with opened := !code.msb}, ?_⟩
    rw [FileOp.attempt, FileOp.after, pending, Workspace.replace]
    cases code.msb
    · rw [Bool.not_false, ite_eq_left (show true = true from rfl),
        List.cons_append, List.append_assoc]
      rfl
    · rfl
  | writing off => exact writeStep row valid bound c
  | closing prev =>
    refine ⟨{c with closed := !code.msb}, ?_⟩
    rw [pending, FileOp.attempt, FileOp.after]
    cases prev.msb <;> cases code.msb <;> rfl
  | mode => exact ⟨{c with success := !code.msb}, rfl⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main.ManifestTrace
