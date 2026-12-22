import Harness.Proofs.Guarantees.AuthorizeQuiet
import Harness.Proofs.ServiceObservable

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Kernel.Spec.Machine JobChannel.HTTPS.Agent
open JobChannel (Bytes)
open scoped JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j l k n m : Nat} {w : TlsWrite}
    {x : TlsExchange} {xs : List TlsExchange}

theorem JournalQuiet.join (a : JournalQuiet r i j) (b : JournalQuiet r j l) :
    JournalQuiet r i l := by
  intro u lo hi
  rcases Nat.lt_or_ge u j with lt | ge
  · exact a u lo lt
  · exact b u ge hi

theorem JournalQuiet.restrict {p q : Nat} (h : JournalQuiet r i j)
    (lo : i ≤ p) (hi : q ≤ j) : JournalQuiet r p q :=
  fun u left right => h u (Nat.le_trans lo left) (Nat.lt_of_lt_of_le right hi)

theorem journalStep (r : KernelRun) (k n : Nat) :
    tlsAttempts r k (n+1) = (observeTls r (k+n) (tlsAttempts r k n).reverse).reverse := by
  simp only [tlsAttempts,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
    List.reverse_reverse]

theorem JournalSilent.same (h : JournalSilent r (k+n)) :
    tlsAttempts r k (n+1) = tlsAttempts r k n := by
  rw [journalStep]
  simp only [observeTls,h.post,h.write,h.returned,h.read,Bool.false_eq_true,
    Bool.false_and,↓reduceIte,List.reverse_reverse]

theorem JournalQuiet.same (h : JournalQuiet r (k+n) (k+m)) (le : n ≤ m) :
    tlsAttempts r k m = tlsAttempts r k n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => rfl
  | succ d ih =>
    change tlsAttempts r k (n+d+1) = tlsAttempts r k n
    rw [(h (k+(n+d)) (by omega) (by omega)).same]
    exact ih (h.restrict (Nat.le_refl _) (by omega))

private theorem miss {p q : Nat} (entry : serviceArrival r i p = true) (ne : pcAt p ≠ pcAt q) :
    serviceArrival r i q = false :=
  Bool.eq_false_iff.mpr fun h => ne ((arrival_iff.mp entry).2.2.symm.trans (arrival_iff.mp h).2.2)

def postBody (r : KernelRun) (tick : Nat) : Bytes :=
  let cpu := (r.state tick).cpu
  serviceBytes r tick (gpr cpu 6) (dword cpu 2).toNat

def writeBuffer (r : KernelRun) (tick : Nat) : TlsWrite :=
  let cpu := (r.state tick).cpu
  {tick, bytes := serviceBytes r tick (gpr cpu 6) (gpr cpu 2).toNat}

def readBlock (r : KernelRun) (tick : Nat) : Bytes :=
  serviceBytes r tick inBuf (dword (r.state tick).cpu 0).toInt.toNat

theorem journalPost (entry : serviceArrival r (k+n) ServiceSite.post = true) :
    tlsAttempts r k (n+1) = tlsAttempts r k n ++
      [{tick := k+n+1, body := postBody r (k+n+1)}] := by
  rw [journalStep]
  simp only [observeTls,entry,↓reduceIte,List.reverse_cons,List.reverse_reverse,postBody]

theorem journalWrite (old : tlsAttempts r k n = xs ++ [x])
    (entry : serviceArrival r (k+n) SecureForeign.mbedtls_ssl_write.pc = true) :
    tlsAttempts r k (n+1) =
      xs ++ [{x with writes := writeBuffer r (k+n+1) :: x.writes}] := by
  have a : serviceArrival r (k+n) ServiceSite.post = false := miss entry (by decide)
  rw [journalStep,old,List.reverse_append]
  simp [observeTls,a,entry,writeBuffer]

theorem journalReturn {ws : List TlsWrite} (old : tlsAttempts r k n = xs ++ [x])
    (pending : x.writes = w :: ws)
    (entry : serviceArrival r (k+n) ServiceSite.writeResume = true) :
    tlsAttempts r k (n+1) = xs ++ [{x with writes :=
      {w with result := some (dword (r.state (k+n+1)).cpu 0).toInt} :: ws}] := by
  have a : serviceArrival r (k+n) ServiceSite.post = false := miss entry (by decide)
  have b : serviceArrival r (k+n) SecureForeign.mbedtls_ssl_write.pc = false :=
    miss entry (by decide)
  rw [journalStep,old,List.reverse_append]
  simp [observeTls,a,b,entry,pending]

theorem journalRead (old : tlsAttempts r k n = xs ++ [x])
    (entry : serviceArrival r (k+n) ServiceSite.readResume = true)
    (positive : 0 < (dword (r.state (k+n+1)).cpu 0).toInt) :
    tlsAttempts r k (n+1) = xs ++ [{x with reads := readBlock r (k+n+1) :: x.reads}] := by
  have a : serviceArrival r (k+n) ServiceSite.post = false := miss entry (by decide)
  have b : serviceArrival r (k+n) SecureForeign.mbedtls_ssl_write.pc = false :=
    miss entry (by decide)
  have c : serviceArrival r (k+n) ServiceSite.writeResume = false := miss entry (by decide)
  rw [journalStep,old,List.reverse_append]
  simp only [observeTls,a,b,c,entry,Bool.false_eq_true,↓reduceIte,Bool.true_and,decide_eq_true_eq]
  rw [ite_eq_left positive]
  simp [readBlock]

theorem journalReadFailed (entry : serviceArrival r (k+n) ServiceSite.readResume = true)
    (failed : ¬ 0 < (dword (r.state (k+n+1)).cpu 0).toInt) :
    tlsAttempts r k (n+1) = tlsAttempts r k n := by
  have a : serviceArrival r (k+n) ServiceSite.post = false := miss entry (by decide)
  have b : serviceArrival r (k+n) SecureForeign.mbedtls_ssl_write.pc = false :=
    miss entry (by decide)
  have c : serviceArrival r (k+n) ServiceSite.writeResume = false := miss entry (by decide)
  rw [journalStep]
  simp only [observeTls,a,b,c,entry,Bool.false_eq_true,↓reduceIte,Bool.true_and,decide_eq_true_eq]
  rw [ite_eq_right failed,List.reverse_reverse]

end Harness.Proofs.ServiceObservable
