import Harness.Proofs.ProcessWorkspaceReleaseSpec
import Harness.Proofs.ProcessWorkspaceRanks
import Harness.Proofs.ProcessWorkOpenClosedSpec
import Harness.Proofs.ProcessToolsFrames

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline.ToolIO Harness.Spec.Runtime
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {k n h j : Nat}

theorem rank_le (le : h ≤ j) :
    rank r k (h,1) ≤ rank r k (j,1) :=
  (ProcessTools.frames_mono r k (Nat.sub_le_sub_right le k)).length_le

private theorem before_pipe (ordinary : OpenNotRun r k n) (pipes : PipeRun r k n)
    (lo : k ≤ h) (lt : h < j) (hi : j < k+n)
    (opened : Call large r.state 1 h) (code : nr r.state h = 4)
    (issued : Call large r.state 1 j) (pipe : nr r.state j = 27) :
    rank r k (h,1) < rank r k (j,1) := by
  obtain ⟨i,f,a,accepted,run⟩ := pipes j (by omega) hi issued pipe
  have atPipe : rank r k (j,1) = i+1 := accepted.1.1
  have hit := ProcessTools.current_at_cut accepted.1 (Nat.le_of_lt hi)
  exact Nat.lt_of_le_of_ne (rank_le (Nat.le_of_lt lt)) fun same =>
    ordinary h lo (by omega) opened code i f a (same.trans atPipe) hit accepted.2.1 run

theorem openClosed (history : Files.History large r.state k (k+n))
    (between : BetweenOpens r k n) (ordinary : OpenNotRun r k n)
    (pipes : PipeRun r k n) : OpenClosed r k n := by
  intro h l j lo le hi opened code next ok issued alloc
  have order := next.order
  have raw : (r.state h).cpu.GPR[0] = 4 := BitVec.eq_of_toNat_eq code
  have number : Files.Number (r.state h) 1 := by
    left
    rw [raw]
    decide
  obtain ⟨t,before,applied,result,_⟩ :=
    history.returned 1 h l lo (by omega) opened number next
  rw [result] at ok
  have later : (r.state j).cpu.GPR[0] = 4 ∨ rank r k (h,1) < rank r k (j,1) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at alloc
    rcases alloc with other | pipe
    · exact .inl (BitVec.eq_of_toNat_eq other)
    · exact .inr (before_pipe ordinary pipes lo (by omega) hi opened code issued pipe)
  obtain ⟨m,tm,mj,close,op,fd⟩ :=
    between h j t lo (by omega) hi opened raw applied (by omega) ok issued later
  have start := applied.order
  have bound : l ≤ m := Nat.le_of_not_gt fun early =>
    next.away m (by omega) early ⟨close.1,close.2.1⟩
  exact ⟨m,bound,mj,close,by unfold nr; rw [op]; rfl,by rw [fd]; rfl⟩

end Harness.Proofs.ProcessWorkspace
