import Harness.Proofs.ProcessWorkspaceOrder
import Harness.Proofs.ProcessWorkRunChildSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees.ProcessView (Call Away)
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessToolFiles (mem_fileCalls)
open Harness.Proofs.ProcessWorkspace (Row rows rank ordered_rows)
open Harness.Proofs.ProcessWorkRun (ChildCalls)

variable {r : KernelRun} {k n j l : Nat} {xs ys : List Row}

structure SetupRows (r : KernelRun) (k j : Nat) (xs : List Row) : Prop where
  order : xs.Pairwise (fun x y => x.1 < y.1)
  mem : ∀ h p, (h,p) ∈ xs ↔ k ≤ h ∧ h < j ∧ p = 1 ∧ Call large r.state 1 h ∧
    ToolIO.FileNumber (r.state h) 1 ∧ (ToolIO.frames r k (h-k)).length = 0

theorem SetupRows.empty (none : ∀ h, k ≤ h → h < j → ¬ Call large r.state 1 h) :
    SetupRows r k j [] := by
  refine ⟨.nil,?_⟩
  intro h p
  exact ⟨fun hit => (List.not_mem_nil hit).elim,
    fun ⟨lo,hi,_,call,_⟩ => (none h lo hi call).elim⟩

theorem SetupRows.extend (log : SetupRows r k j xs) (le : j ≤ l)
    (quiet : ∀ h, j ≤ h → h < l → Call large r.state 1 h →
      ToolIO.FileNumber (r.state h) 1 → (ToolIO.frames r k (h-k)).length ≠ 0) :
    SetupRows r k l xs := by
  refine ⟨log.order,?_⟩
  intro h p
  rw [log.mem]
  constructor
  · exact fun ⟨lo,hi,rest⟩ => ⟨lo,Nat.lt_of_lt_of_le hi le,rest⟩
  · rintro ⟨lo,hi,eq,call,file,zero⟩
    exact ⟨lo,Nat.lt_of_not_le (fun ge => quiet h ge hi call file zero),eq,call,file,zero⟩

theorem SetupRows.issue (log : SetupRows r k j xs) (lo : k ≤ j)
    (call : Call large r.state 1 j) (file : ToolIO.FileNumber (r.state j) 1)
    (empty : Pipes.taken r k (j-k) .command = []) :
    SetupRows r k (j+1) (xs ++ [(j,1)]) := by
  have zero : (ToolIO.frames r k (j-k)).length = 0 := by
    unfold ToolIO.frames
    rw [empty]
    rfl
  constructor
  · rw [List.pairwise_append]
    refine ⟨log.order,by simp,?_⟩
    rintro ⟨h,p⟩ mem y last
    obtain rfl := List.mem_singleton.mp last
    exact ((log.mem h p).mp mem).2.1
  intro h p
  rw [List.mem_append,List.mem_singleton,log.mem]
  constructor
  · rintro (⟨lower,upper,rest⟩ | eq)
    · exact ⟨lower,Nat.lt_succ_of_lt upper,rest⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨lo,Nat.lt_succ_self _,rfl,call,file,zero⟩
  · rintro ⟨lower,upper,eq,rest⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ upper) with rfl | lt
    · exact .inr (by rw [eq])
    · exact .inl ⟨lower,lt,eq,rest⟩

theorem SetupRows.away (log : SetupRows r k (j+1) xs) (lt : j < l)
    (away : Away r.state 1 j l) : SetupRows r k l xs :=
  log.extend lt (fun h lo hi call => (away h lo hi ⟨call.1,call.2.1⟩).elim)

private theorem sameRows (left : xs.Pairwise (fun x y => x.1 < y.1))
    (right : ys.Pairwise (fun x y => x.1 < y.1))
    (members : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (List.not_mem_nil ((members y).mpr List.mem_cons_self)).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (List.not_mem_nil ((members x).mp List.mem_cons_self)).elim
    | cons y ys =>
      obtain ⟨small,l⟩ := List.pairwise_cons.mp left
      obtain ⟨least,rgt⟩ := List.pairwise_cons.mp right
      have eq : x = y := by
        rcases List.mem_cons.mp ((members x).mp List.mem_cons_self) with eq | hx
        · exact eq
        rcases List.mem_cons.mp ((members y).mpr List.mem_cons_self) with eq | hy
        · exact eq.symm
        exact (Nat.lt_asymm (small y hy) (least x hx)).elim
      subst y
      apply congrArg (List.cons x)
      apply ih l rgt
      intro z
      constructor
      · intro hz
        exact (List.mem_cons.mp ((members z).mp (List.mem_cons_of_mem _ hz))).resolve_left
          (fun eq => Nat.ne_of_lt (small z hz) (congrArg Prod.fst eq.symm))
      · intro hz
        exact (List.mem_cons.mp ((members z).mpr (List.mem_cons_of_mem _ hz))).resolve_left
          (fun eq => Nat.ne_of_lt (least z hz) (congrArg Prod.fst eq.symm))

theorem SetupRows.all (log : SetupRows r k (k+n) xs) (children : ChildCalls r k n) :
    rows r k n 0 = xs := by
  apply sameRows ordered_rows log.order
  rintro ⟨h,p⟩
  rw [log.mem]
  simp only [rows,List.mem_filter,beq_iff_eq,rank]
  constructor
  · rintro ⟨member,zero⟩
    have parent : p = 1 := by
      apply Classical.byContradiction
      intro child
      obtain ⟨i,f,a,seen,_⟩ := children member child
      exact Nat.succ_ne_zero i (seen.1.1.symm.trans zero)
    subst p
    obtain ⟨lo,hi,call,_,file⟩ := mem_fileCalls.mp member
    exact ⟨lo,hi,rfl,call,file,zero⟩
  · rintro ⟨lo,hi,rfl,call,file,zero⟩
    exact ⟨mem_fileCalls.mpr ⟨lo,hi,call,.inl rfl,file⟩,zero⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
