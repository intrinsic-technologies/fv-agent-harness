import Harness.Proofs.ProcessWorkspaceBalance

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent JobChannel.Harness
open Workspace (Request Attempt)

variable {r : KernelRun} {k stop h j t : Nat} {full : Prop} {xs : List Row}
  {qs : List Request} {a : Attempt} {x : Row}

def Boundary (r : KernelRun) (j : Nat) (full : Prop) (xs : List Row) : Prop :=
  (full ∧ ∀ x ∈ xs, x.1 < j) ∨ ((j,1) ∈ xs ∧ (r.state j).cpu.GPR[0] = 4)

private theorem Boundary.step (endAt : Boundary r j full (x :: xs))
    (order : ∀ y ∈ xs, x.1 < y.1)
    (no : x.1 = j → (r.state j).cpu.GPR[0] = 4 → False) :
    x.1 < j ∧ Boundary r j full xs := by
  rcases endAt with ⟨done,bounds⟩ | ⟨mem,op⟩
  · exact ⟨bounds x (.head _),.inl ⟨done,fun y hit => bounds y (.tail _ hit)⟩⟩
  rcases List.mem_cons.mp mem with eq | tail
  · subst x
    exact (no rfl op).elim
  · exact ⟨order _ tail,.inr ⟨tail,op⟩⟩

private theorem arguments {q : Request} (request : q.attempt = some a)
    (issued : Issued r k x.1 x.2 q) : Arguments (r.state x.1) x.2 a.op := by
  cases q with
  | setup | direct =>
    obtain rfl := Option.some.inj request
    exact issued.2.2
  | _ => exact False.elim issued

private theorem success (report : Reported r h stop a)
    (applied : Files.Applied r.state h t) (le : t ≤ stop)
    (ok : (r.state t).cpu.GPR[0].toInt ≥ 0) : a.ok = true := by
  have outcome := (report t le applied).1
  unfold KernelRamfs.ResultAt at outcome
  split at outcome
  · assumption
  · have small (v : BitVec 64) (pos : 0 ≤ v.toInt) : v.toNat < 2 ^ 63 := by
      have bound : v.toNat < 2 ^ 64 := v.isLt
      rw [BitVec.toInt_eq_toNat_cond] at pos
      split at pos <;> omega
    exact False.elim (Nat.not_le_of_lt (small (r.state t).cpu.GPR[0] ok) outcome)

private theorem find_close (matched : Matches r k stop full xs qs)
    (close : NextClose (qs.filterMap Request.attempt))
    (ordered : xs.Pairwise (fun x y => x.1 < y.1))
    (endAt : Boundary r j full xs) :
    ∃ m, (m,1) ∈ xs ∧ m < j ∧ (r.state m).cpu.GPR[0] = 5 ∧ (r.state m).cpu.GPR[7] = 2 := by
  induction matched with
  | nil empty =>
    rcases endAt with ⟨done,_⟩ | ⟨mem,_⟩
    · rw [empty done,List.filterMap_nil] at close
      cases close
    · contradiction
  | @cons x xs q qs row _matchedTail ih =>
    obtain ⟨a,request,issued,record,_⟩ := row
    have args := arguments (x := x) request issued
    obtain ⟨order,tail⟩ := List.pairwise_cons.mp ordered
    rw [List.filterMap_cons_some request] at close
    have pass (no : KernelRamfs.nr a.op ≠ 4) : x.1 < j ∧ Boundary r j full xs := by
      apply endAt.step order
      intro same code
      have num := args.1
      rw [same,code] at num
      exact no num.symm
    cases close with
    | hit op =>
      have before := (pass (by rw [op]; decide)).1
      rw [op] at record args
      have eq : x.2 = 1 := record.1
      refine ⟨x.1,?_,before,BitVec.eq_of_toNat_eq args.1,BitVec.eq_of_toNat_eq args.2.1⟩
      rw [← eq]
      exact .head _
    | skip no more =>
      obtain ⟨m,mem,lt,code,fd⟩ := ih more tail (pass no).2
      exact ⟨m,.tail _ mem,lt,code,fd⟩

theorem matched_close (matched : Matches r k stop full xs qs)
    (balanced : Balanced (qs.filterMap Request.attempt))
    (ordered : xs.Pairwise (fun x y => x.1 < y.1))
    (endAt : Boundary r j full xs) (mem : (h,1) ∈ xs)
    (lt : h < j) (code : (r.state h).cpu.GPR[0] = 4)
    (applied : Files.Applied r.state h t) (le : t ≤ stop)
    (ok : (r.state t).cpu.GPR[0].toInt ≥ 0) :
    ∃ m, (m,1) ∈ xs ∧ h < m ∧ m < j ∧ (r.state m).cpu.GPR[0] = 5 ∧
      (r.state m).cpu.GPR[7] = 2 := by
  induction matched with
  | nil => contradiction
  | @cons x xs q qs row matchedTail ih =>
    obtain ⟨a,request,issued,_,report⟩ := row
    obtain ⟨order,tail⟩ := List.pairwise_cons.mp ordered
    rw [List.filterMap_cons_some request] at balanced
    cases balanced with
    | cons here rest =>
      have before : x.1 < j := by
        rcases List.mem_cons.mp mem with eq | after
        · subst x
          exact lt
        · exact Nat.lt_trans (order _ after) lt
      have bound := (endAt.step order (fun eq _ => (Nat.ne_of_lt before) eq)).2
      rcases List.mem_cons.mp mem with eq | after
      · subst x
        have args := arguments (x := (h,1)) request issued
        have num : KernelRamfs.nr a.op = 4 := by
          rw [← args.1]
          change (r.state h).cpu.GPR[0].toNat = 4
          rw [code]
          rfl
        have next := here num (success report applied le ok)
        obtain ⟨m,hit,mj,op,fd⟩ := find_close (j := j) matchedTail next tail bound
        exact ⟨m,.tail _ hit,order _ hit,mj,op,fd⟩
      · obtain ⟨m,hit,hm,mj,op,fd⟩ := ih rest tail bound after
        exact ⟨m,.tail _ hit,hm,mj,op,fd⟩

end Harness.Proofs.ProcessWorkspace
