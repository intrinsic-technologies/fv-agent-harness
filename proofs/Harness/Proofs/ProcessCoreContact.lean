import Harness.Proofs.ProcessCoreEvents

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution
open _root_.JobChannel.Harness (Pipe)
open Pipes (Tape Checked index)
variable {r : KernelRun} {k n i j t : Nat} {log : Tape} {d e : Pipe}
  {data : Bytes} {who : Attribution}

private theorem same_pipe {s : Slot} {w v : Bool}
    (a : ProcessView.Endpoint r.state s j (index d) w) (b : ProcessView.Endpoint r.state s j (index e) v) :
    d = e := by
  obtain ⟨_,fd,o,f,⟨number,_⟩,_,lane⟩ := a
  obtain ⟨_,fd',o',f',⟨number',_⟩,_,lane'⟩ := b
  obtain rfl : fd = fd' := Fin.ext (f.trans f'.symm)
  obtain rfl : o = o' := Fin.ext (Nat.add_right_cancel (number.symm.trans number'))
  have h := lane.symm.trans lane'
  cases d <;> cases e <;> first | rfl | exact False.elim (by revert h; decide)

section Interval

variable (kernel : Kernel) (cov : r.Covered (k+n))
    (ok : Checked r k log n) (hist : PipeHistory who large r.state k (k+n))
    (hi : j ≤ n) (user : User r.state (k+i) 2)
    (away : Away r.state 2 (k+i) (k+j)) (ep : ProcessView.Endpoint r.state 2 (k+i) (index d) d.writes)

include kernel cov ok hist hi user away ep

private theorem from_call (le : i ≤ t) (lt : t < j) (event : (log t).event.core e ≠ []) :
    d = e ∧ who (k+t) = (2,k+i) ∧ i < t ∧
      Issuer large r.state k (k+t) (index e) e.writes ((log t).event.core e) 2 (k+i) := by
  obtain ⟨a,eq,lo,up,h⟩ := since_user kernel cov ok hist user le
    (Nat.lt_of_lt_of_le lt hi) event
  obtain rfl : i = a := Nat.le_antisymm lo (Nat.le_of_not_gt fun before =>
    away (k+a) (by omega) (by omega) ⟨h.call.1,h.call.2.1⟩)
  exact ⟨same_pipe ep h.endpoint,eq,up,h⟩

theorem no_contact (lo : i ≤ j)
    (none : ∀ t < k+j, ∀ xs, Commit r.state k t (index d) d.writes xs → who t ≠ (2,k+i)) :
    Core.Unobserved log i j := by
  refine ⟨lo,?_⟩
  intro t le lt e
  apply Classical.byContradiction
  intro event
  obtain ⟨rfl,eq,_⟩ := from_call kernel cov ok hist hi user away ep le lt event
  exact none (k+t) (by omega) _ ((core_commit ok (show t < n by omega)).mpr ⟨event,rfl⟩) eq

variable (num : nr r.state (k+i) = scalar d.writes)
include num

theorem one_contact (lo : i < t) (lt : t < j)
    (cm : Commit r.state k (k+t) (index d) d.writes data) (eq : who (k+t) = (2,k+i)) :
    Core.Contact log i j d data := by
  obtain ⟨ne,atTick⟩ := (core_commit ok (show t < n by omega)).mp cm
  have event : (log t).event.core d ≠ [] := by rw [atTick]; exact ne
  have single (u : Nat) (a : i ≤ u) (b : u < j) (diff : t ≠ u) (e : Pipe) :
      (log u).event.core e = [] := by
    apply Classical.byContradiction
    intro obs
    obtain ⟨rfl,id,_⟩ := from_call kernel cov ok hist hi user away ep a b obs
    have other := (core_commit ok (show u < n by omega)).mpr ⟨obs,rfl⟩
    exact diff (Nat.add_left_cancel (hist.once (k+t) (by omega) (k+u) (by omega)
      _ _ _ _ _ _ cm other eq id num))
  refine .one (t := t) ⟨Nat.le_of_lt lo,?_⟩ ?_ ⟨lt,?_⟩
  · exact fun u a b => single u a (by omega) (by omega)
  · rw [← atTick]
    exact packet_of_core event
  · exact fun u a b => single u (by omega) b (by omega)

theorem pending_contact (lo : i ≤ j) :
    Core.Unobserved log i j ∨ ∃ t, i < t ∧ t < j ∧ ∃ xs, xs ≠ [] ∧
      Core.Contact log i j d xs ∧ Copied r.state 2 (k+i) (k+t) (index d) d.writes xs := by
  by_cases quiet : Core.Unobserved log i j
  · exact .inl quiet
  have visible : ∃ t, i ≤ t ∧ t < j ∧ ∃ e, (log t).event.core e ≠ [] := by
    apply Classical.byContradiction
    exact fun h => quiet ⟨lo,fun t a b e => Classical.byContradiction fun ne => h ⟨t,a,b,e,ne⟩⟩
  obtain ⟨t,a,b,e,obs⟩ := visible
  obtain ⟨rfl,id,before,orig⟩ := from_call kernel cov ok hist hi user away ep a b obs
  have cm := (core_commit ok (show t < n by omega)).mpr ⟨obs,rfl⟩
  refine .inr ⟨t,before,b,_,obs,one_contact kernel cov ok hist hi user away ep num before b cm id,?_⟩
  rcases orig.operation with ⟨_,copy⟩ | vector
  · exact copy
  · omega

theorem returned_contact (lo : i ≤ j)
    (result : PipeResult who large r.state k 2 (k+i) (k+j) (index d) d.writes) :
    let x := r.state (k+i)
    let y := r.state (k+j)
    ∃ xs, Core.Contact log i j d xs ∧
      ((xs = [] ∧ y.cpu.GPR[0].toInt ≤ 0 ∧ Unchanged 2 x y) ∨
      (xs ≠ [] ∧ y.cpu.GPR[0].toNat = xs.length ∧
        ProcessView.Frame 2 x y (Buffer x 2 x.cpu.GPR[6].toNat (if d.writes then 0 else xs.length)) ∧
        (d.writes = false → BytesAt y 2 x.cpu.GPR[6].toNat xs) ∧
        ∃ t, i < t ∧ t < j ∧ Copied r.state 2 (k+i) (k+t) (index d) d.writes xs)) := by
  rcases result with ⟨empty,keep,none⟩ | ⟨u,b,xs,cm,id,orig,copy,ans,keep,placed⟩
  · refine ⟨[],.none (no_contact kernel cov ok hist hi user away ep lo none),.inl ⟨rfl,?_,keep⟩⟩
    rcases empty with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h,_⟩ <;> rw [h] <;> decide
  · have a := orig.order.2
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le cm.1
    have event := (core_commit ok (show t < n by omega)).mp cm
    refine ⟨xs,one_contact kernel cov ok hist hi user away ep num (by omega) (by omega) cm id,
      .inr ⟨event.1,ans,keep,placed,t,by omega,by omega,copy⟩⟩

end Interval

end JobChannel.HTTPS.Agent.ProcessCore
