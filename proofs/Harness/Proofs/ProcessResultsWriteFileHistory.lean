import Harness.Proofs.ProcessWorkWriteResult

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessResults.WriteFile
open Harness.Spec.Headline
open Harness.Proofs.ProcessWorkWrite (EventAt Events writeResult)
open _root_.JobChannel.Harness
open ResultIO (WriteLoop)

variable {r : KernelRun} {k n : Nat} {es : List ResultIO.Event} {e : ResultIO.Event}
  {xs : List Workspace.Attempt} {x : Workspace.Attempt} {bs : Bytes}

private theorem reported (h : EventAt r k n e x) :
    KernelRamfs.ResultAt (r.state e.resume).cpu.GPR[0].toNat x := by
  obtain ⟨t,lt,applied,same,_⟩ := h.file.2.2
  have report := (h.outcome.1 t (Nat.le_trans (Nat.le_of_lt lt) h.bound) applied).1
  rw [same] at report
  exact report

private theorem accepted {c : Nat}
    (h : EventAt r k n e ⟨.write 2 bs c,true⟩) (hc : c ≤ 4096) : e.code r = c := by
  have rep := reported h
  change (r.state e.resume).cpu.GPR[0].toNat = c ∧ c ≤ count bs at rep
  have small : 2 * (r.state e.resume).cpu.GPR[0].toNat < 2 ^ 64 := by
    rw [rep.1]
    omega
  rw [ResultIO.Event.code,BitVec.toInt_eq_toNat_of_lt small,rep.1]

private theorem denied (h : EventAt r k n e ⟨.write 2 bs 0,false⟩) : e.code r < 0 := by
  have rep := reported h
  change 2 ^ 63 ≤ (r.state e.resume).cpu.GPR[0].toNat at rep
  unfold ResultIO.Event.code
  apply BitVec.toInt_neg_of_msb_true
  rw [BitVec.msb_eq_decide]
  exact decide_eq_true rep

private theorem eventCount (h : Events r k n es xs) : es.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem splitClose (h : Events r k n (es ++ [e]) (xs ++ [x])) :
    Events r k n es xs ∧ EventAt r k n e x := by
  have len := eventCount h
  simp only [List.length_append,List.length_singleton] at len
  induction es generalizing xs with
  | nil =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_nil] at len; omega)
    subst xs
    cases h with
    | cons call _ => exact ⟨.nil,call⟩
  | cons a tail ih =>
    cases xs with
    | nil => simp at len
    | cons b rest =>
      simp only [List.cons_append] at h
      cases h with
      | cons call more =>
        obtain ⟨mid,last⟩ := ih more (by simp only [List.length_cons] at len; omega)
        exact ⟨.cons call mid,last⟩

private def lastCode (r : KernelRun) (es : List ResultIO.Event) : Int :=
  (es.getLast?.map (fun e => e.code r)).getD 0

private def Complete (r : KernelRun) (k : Nat) (bs : Bytes) (es : List ResultIO.Event)
    (ok : Bool) : Prop :=
  if ok then WriteLoop r k bs es .changed
  else lastCode r es < 0 ∧ WriteLoop r k bs es (.failed .write (lastCode r es))

private theorem noWrites (h : Events r k n es []) : Complete r k [] es true := by
  cases h
  exact WriteLoop.done

private theorem lastFailed (nonempty : bs ≠ [])
    (h : Events r k n es [⟨.write 2 bs 0,false⟩]) : Complete r k bs es false := by
  cases h with
  | cons call tail =>
    cases tail
    have neg := denied call
    refine ⟨neg,?_⟩
    have err := WriteLoop.error nonempty call.file (Int.le_of_lt neg)
    rw [ite_eq_right (Int.ne_of_lt neg)] at err
    exact err

private theorem remaining (chunks : List Nat)
    (h : Events r k n es (Workspace.writeFull bs chunks).1) :
    Complete r k bs es (Workspace.writeFull bs chunks).2 := by
  induction chunks generalizing bs es with
  | nil =>
    cases bs with
    | nil => exact noWrites h
    | cons _ _ => exact lastFailed (List.cons_ne_nil _ _) h
  | cons c cs ih =>
    by_cases empty : bs = []
    · subst bs
      exact noWrites h
    have ne : bs.isEmpty = false := by simpa using empty
    by_cases valid : 0 < c ∧ c ≤ count bs
    · simp only [Workspace.writeFull,ne,Bool.false_eq_true,ite_false,ite_eq_left valid] at h ⊢
      cases h with
      | cons call tail =>
        rename_i head rest
        obtain ⟨_,cap,len⟩ := count_bounds empty
        have code := accepted call (Nat.le_trans valid.2 cap)
        have recResult := ih tail
        unfold Complete at recResult ⊢
        split at recResult <;> rename_i ok
        · rw [ite_eq_left ok]
          exact .more call.file code valid.1 (Nat.le_trans valid.2 len) recResult
        · rw [ite_eq_right ok]
          have nonempty : rest ≠ [] := by
            intro eq
            have neg := recResult.1
            rw [eq] at neg
            exact (by decide : ¬ (0 : Int) < 0) neg
          have last : lastCode r (head :: rest) = lastCode r rest := by
            unfold lastCode
            rw [List.getLast?_cons_of_ne_nil nonempty]
          rw [last]
          exact ⟨recResult.1,.more call.file code valid.1 (Nat.le_trans valid.2 len) recResult.2⟩
    · simp only [Workspace.writeFull,ne,Bool.false_eq_true,ite_false,ite_eq_right valid] at h ⊢
      exact lastFailed empty h

theorem writes {a : Tools.Action} {c : Workspace.Choices}
    (h : Events r k n es (Workspace.writeFull a.value c.chunks).1) :
    WriteLoop r k a.value es (afterClose (writeResult r a c es)) := by
  have run := remaining c.chunks h
  unfold writeResult afterClose
  unfold Complete at run
  split at run <;> rename_i ok
  · rw [ite_eq_left ok,ite_eq_right (by omega)]
    exact run
  · rw [ite_eq_right ok]
    change WriteLoop r k a.value es
      (if lastCode r es < 0 then .failed .write (lastCode r es) else .changed)
    rw [ite_eq_left run.1]
    exact run.2

end JobChannel.HTTPS.Agent.ProcessResults.WriteFile
