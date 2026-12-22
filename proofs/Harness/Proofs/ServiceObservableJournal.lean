import Harness.Proofs.ServiceObservable
import Harness.Proofs.ServiceObservableStream

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Kernel.Spec.Machine JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel (Bytes)

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n i : Nat}

def recorded (offset : Nat) : List TlsWrite → List (Nat × Bytes)
  | [] => []
  | w :: ws => (offset,w.bytes) :: recorded (offset + w.accepted.length) ws

private theorem record_next (ws : List TlsWrite) (w : TlsWrite) (offset : Nat) :
    recorded offset (ws ++ [w]) = recorded offset ws ++
      [(offset + (ws.flatMap TlsWrite.accepted).length,w.bytes)] := by
  induction ws generalizing offset with
  | nil => simp [recorded]
  | cons x xs ih =>
    rw [List.cons_append,recorded,recorded,ih,List.cons_append,List.flatMap_cons,
      List.length_append,Nat.add_assoc]

theorem record_member {ws : List TlsWrite} {p : Nat × Bytes} {offset : Nat}
    (mem : p ∈ recorded offset ws) :
    ∃ before w after, ws = before ++ w :: after ∧
      p = (offset + (before.flatMap TlsWrite.accepted).length,w.bytes) := by
  induction ws generalizing offset with
  | nil => simp [recorded] at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨[],x,xs,rfl,rfl⟩
    obtain ⟨before,w,after,h,eq⟩ := ih mem
    refine ⟨x :: before,w,after,by rw [h,List.cons_append],?_⟩
    rw [eq,List.flatMap_cons,List.length_append,Nat.add_assoc]

private def chronological (xs : List TlsExchange) : List TlsWrite := writes xs.reverse

private theorem newest (x : TlsExchange) (xs : List TlsExchange) :
    chronological (x :: xs) = chronological xs ++ x.writes.reverse := by
  simp only [chronological,writes,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

private theorem decompose (xs : List TlsExchange) (tick : Nat) :
    chronological xs = chronological (xs.drop 1) ++
      (xs.headD { tick := tick, body := [] }).writes.reverse := by
  cases xs with
  | nil => rfl
  | cons x xs => exact newest x xs

private theorem no_post_write (atPost : serviceArrival r i ServiceSite.post = true) :
    serviceArrival r i SecureForeign.mbedtls_ssl_write.pc = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := (arrival_iff.mp atPost).2.2.symm.trans (arrival_iff.mp h).2.2
  exact (by decide : pcAt ServiceSite.post ≠ pcAt SecureForeign.mbedtls_ssl_write.pc) eq

private theorem observe_entry (r : KernelRun) (i : Nat) (xs : List TlsExchange) :
    let s := (r.state (i+1)).cpu
    let raw := serviceBytes r (i+1) (gpr s 6) (gpr s 2).toNat
    let count := ((chronological xs).flatMap TlsWrite.accepted).length
    recorded 0 (chronological (observeTls r i xs)) =
      recorded 0 (chronological xs) ++
        (if serviceArrival r i SecureForeign.mbedtls_ssl_write.pc then [(count,raw)] else []) := by
  have latest := decompose xs (i+1)
  simp only [observeTls]
  split
  · rename_i post
    simp only [no_post_write post,Bool.false_eq_true,↓reduceIte,newest,
      List.reverse_nil,List.append_nil]
  split
  · rw [newest]
    simp only [List.reverse_cons,← List.append_assoc,← latest,record_next,Nat.zero_add]
  rw [List.append_nil]
  split
  · split
    · rename_i _ _ h
      rw [newest,latest,h,List.reverse_cons,List.reverse_cons,← List.append_assoc,
        ← List.append_assoc,record_next,record_next]
    · rfl
  split
  · rw [newest]
    exact congrArg (recorded 0) latest.symm
  · rfl

theorem attempted_eq (r : KernelRun) (k n : Nat) :
    tlsAttempted r k n = recorded 0 (writes (tlsAttempts r k n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold tlsAttempted at ih ⊢
    rw [List.range_succ,List.filterMap_append,ih]
    let xs := (List.range n).foldl (fun xs i => observeTls r (k+i) xs) []
    have next : writes (tlsAttempts r k (n+1)) = chronological (observeTls r (k+n) xs) := by
      rw [tlsAttempts,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rfl
    have previous : chronological xs = writes (tlsAttempts r k n) := rfl
    rw [next,observe_entry,previous,accepted_eq]
    by_cases h : serviceArrival r (k+n) SecureForeign.mbedtls_ssl_write.pc = true <;>
      simp only [List.filterMap_cons,List.filterMap_nil,h,Bool.false_eq_true,↓reduceIte,tlsAccepted]

end Harness.Proofs.ServiceObservable
