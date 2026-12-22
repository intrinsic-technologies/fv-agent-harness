import Harness.Proofs.ProcessWorkspaceOrder
import Harness.Proofs.ProcessWorkspaceMatchedClose
import Harness.Proofs.ProcessWorkspaceClosed

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO Harness.Spec.Runtime
open Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent JobChannel.Harness
open Workspace (Request)

variable {r : KernelRun} {k n h j d : Nat}

private theorem open_row (lo : k ≤ h) (hi : h < k+n)
    (call : Call large r.state 1 h) (code : (r.state h).cpu.GPR[0] = 4)
    (eq : rank r k (h,1) = d) : (h,1) ∈ rows r k n d := by
  refine List.mem_filter.mpr ⟨mem_fileCalls.mpr ⟨lo,hi,call,.inl rfl,?_⟩,beq_iff_eq.mpr eq⟩
  left
  rw [code]
  decide

private theorem rank_bound (hi : h < k+n) :
    rank r k (h,1) ≤ (frames r k n).length :=
  (ProcessTools.frames_mono r k (show h-k ≤ n by omega)).length_le

private theorem group_at_open (ordinary : OpenNotRun r k n)
    (startup : Startup r k n) (rejected : Rejected r k n)
    (cmd : ∀ tool, tool ≠ .run → Command r k n tool)
    (lo : k ≤ h) (hi : h < k+n) (call : Call large r.state 1 h)
    (code : (r.state h).cpu.GPR[0] = 4) (eq : rank r k (h,1) = d) :
    ∃ qs : List Request, Matches r k (k+n) (d < (frames r k n).length) (rows r k n d) qs ∧
      Balanced (qs.filterMap Request.attempt) := by
  cases d with
  | zero =>
    obtain ⟨setup,start,_⟩ := startup
    rw [List.length_pos_iff]
    exact ⟨_,start,balanced_startup _⟩
  | succ i =>
    have bound := rank_bound (r := r) hi
    have index : i < (frames r k n).length := by omega
    let f := (frames r k n)[i]
    have hit : (frames r k n)[i]? = some f := List.getElem?_eq_getElem index
    cases prepared : Tools.prepare f with
    | none =>
      have seen := open_row lo hi call code eq
      rw [rejected _ _ hit prepared] at seen
      contradiction
    | some a =>
      have raw : nr r.state h = 4 := by unfold nr; rw [code]; rfl
      have direct := ordinary h lo hi call raw i f a eq hit prepared
      obtain ⟨c,matched⟩ := cmd a.tool direct i f a hit prepared rfl
      exact ⟨_,matched,balanced_direct i a c⟩

private theorem boundary_of_later (lo : k ≤ h) (lt : h < j) (hi : j < k+n)
    (issued : Call large r.state 1 j)
    (later : (r.state j).cpu.GPR[0] = 4 ∨ rank r k (h,1) < rank r k (j,1)) :
    Boundary r j (rank r k (h,1) < (frames r k n).length)
      (rows r k n (rank r k (h,1))) := by
  by_cases next : rank r k (h,1) < rank r k (j,1)
  · refine .inl ⟨Nat.lt_of_lt_of_le next (rank_bound hi),?_⟩
    rintro ⟨l,p⟩ mem
    have same : rank r k (l,p) = rank r k (h,1) :=
      beq_iff_eq.mp (List.mem_filter.mp mem).2
    apply Nat.lt_of_not_ge
    intro after
    have le : rank r k (j,1) ≤ rank r k (l,p) := rank_le (r := r) (k := k) after
    exact Nat.not_lt_of_le (Nat.le_trans le (Nat.le_of_eq same)) next
  · have code := later.resolve_right next
    have eq := Nat.le_antisymm (Nat.le_of_not_gt next) (rank_le (Nat.le_of_lt lt))
    exact .inr ⟨open_row (by omega) hi issued code eq,code⟩

theorem betweenOpens (ordinary : OpenNotRun r k n)
    (startup : Startup r k n) (rejected : Rejected r k n)
    (listing : Command r k n .listDir) (read : Command r k n .readFile)
    (write : Command r k n .writeFile) (stat : Command r k n .stat)
    (chmod : Command r k n .chmod) (rename : Command r k n .rename) :
    BetweenOpens r k n := by
  have cmd : ∀ tool, tool ≠ .run → Command r k n tool := by
    intro tool direct
    cases tool <;> first | assumption | exact (direct rfl).elim
  intro h j t lo lt hi call code applied tj ok issued later
  have bound : h < k+n := Nat.lt_trans lt hi
  obtain ⟨qs,matched,balanced⟩ :=
    group_at_open ordinary startup rejected cmd lo bound call code rfl
  have endAt := boundary_of_later lo lt hi issued later
  obtain ⟨m,mem,hm,mj,op,fd⟩ := matched_close matched balanced ordered_rows endAt
    (open_row lo bound call code rfl) lt code applied (by omega) ok
  have close := (mem_fileCalls.mp (List.mem_filter.mp mem).1).2.2.1
  have tm : t < m := by
    apply Nat.lt_of_not_ge
    intro early
    have zero := applied.kernel m hm early
    have user := close.1
    omega
  exact ⟨m,tm,mj,close,op,fd⟩

end Harness.Proofs.ProcessWorkspace
