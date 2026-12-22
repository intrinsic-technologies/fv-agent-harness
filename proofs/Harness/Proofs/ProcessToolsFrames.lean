import Harness.Spec.Tools.Observable
import Harness.Proofs.ToolsElfMain
import Harness.Proofs.PipeTransferJournal

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ProcessTools
open _root_.JobChannel.Harness Harness.Spec.Headline
open JobChannel.Controller (ReplyHead)

variable {r : KernelRun} {k j l i n : Nat} {f : Frame} {pre : List Frame}
  {raw body : Bytes} {h : ReplyHead}

private theorem drain_complete (ok : ∀ f ∈ pre, f.ok .command) (fuel : pre.length ≤ n) :
    drain .command n (stream pre) = pre := by
  induction pre generalizing n with
  | nil => cases n <;> rfl
  | cons f fs ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      obtain ⟨head,rest⟩ := List.forall_mem_cons.mp ok
      change drain .command (n+1) (f.bytes ++ stream fs) = _
      rw [drain,parse_encoded head]
      exact congrArg (List.cons f) (ih rest (Nat.le_of_succ_le_succ fuel))

private theorem room (fs : List Frame) : fs.length ≤ (stream fs).length := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    change (fs.length + 1) ≤ (f.bytes ++ stream fs).length
    simp only [Frame.bytes,Frame.header,List.length_append,List.length_cons]
    omega

theorem current_of_stream (ok : ∀ g ∈ pre, g.ok .command) (valid : f.ok .command)
    (taken : Pipes.taken r k (j-k) .command = stream pre ++ f.bytes) :
    ToolIO.Current r k j pre.length f := by
  have same : Pipes.taken r k (j-k) .command = stream (pre ++ [f]) := by
    simpa only [stream,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using taken
  have got : ToolIO.frames r k (j-k) = pre ++ [f] := by
    unfold ToolIO.frames
    rw [same]
    apply drain_complete _ (room _)
    intro g mem
    rcases List.mem_append.mp mem with inPre | last
    · exact ok _ inPre
    · have eq := List.mem_singleton.mp last
      exact eq.symm ▸ valid
  unfold ToolIO.Current
  rw [got]
  exact ⟨by simp,by simp,same⟩

theorem current_of_read (ok : ∀ g ∈ pre, g.ok .command)
    (accepted : ToolsElf.afterHeader h = 0x10a) (length : body.length = h.size)
    (taken : Pipes.taken r k (j-k) .command = stream pre ++ h.bytes ++ body) :
    ToolIO.Current r k j pre.length ⟨h.tag,body⟩ := by
  refine current_of_stream ok ?_ ?_
  · change Pipe.command.accepts h.tag body.length = true
    rw [length]; exact (ToolsElf.headerDecision h).mp accepted
  · simp only [taken,Frame.bytes,Frame.header,length,Controller.ReplyHead.bytes,List.append_assoc]

theorem current_later (current : ToolIO.Current r k j i f)
    (same : Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command) :
    ToolIO.Current r k l i f := by
  unfold ToolIO.Current ToolIO.frames at current ⊢
  rw [same]
  exact current

private theorem drain_mono (more : n ≤ l) (tail : Bytes) :
    drain .command n raw <+: drain .command l (raw ++ tail) := by
  induction n generalizing raw l with
  | zero => simp [drain]
  | succ n ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [drain]
      cases h : parse .command raw with
      | invalid | partialFrame => simp
      | got f rest =>
        obtain ⟨ok,eq⟩ := parse_exact h
        rw [eq,List.append_assoc,drain,parse_encoded ok]
        obtain ⟨extra,part⟩ := ih (raw := rest) (Nat.le_of_succ_le_succ more)
        exact ⟨extra,congrArg (List.cons f) part⟩

theorem frames_mono (r : KernelRun) (k : Nat) (le : j ≤ l) :
    ToolIO.frames r k j <+: ToolIO.frames r k l := by
  have bytes := (Pipes.longer le r k .command).2
  obtain ⟨tail,eq⟩ := bytes
  unfold ToolIO.frames
  rw [← eq]
  exact drain_mono (by rw [List.length_append]; omega) tail

theorem current_at_cut (current : ToolIO.Current r k j i f) (bound : j ≤ k+n) :
    (ToolIO.frames r k n)[i]? = some f := by
  obtain ⟨size,hit,_⟩ := current
  obtain ⟨tail,eq⟩ := frames_mono r k (show j-k ≤ n by omega)
  rw [← eq,List.getElem?_append_left (by omega),hit]

end JobChannel.HTTPS.Agent.ProcessTools
