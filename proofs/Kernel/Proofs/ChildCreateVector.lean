import Kernel.Proofs.ChildCreateRetry
import Kernel.Proofs.ChildRowReadCommit
import Kernel.Proofs.ChildRowScalar
import Kernel.Proofs.ProcessPipeVectorRowsDispatch
import Kernel.Proofs.ProcessPipeVectorRowsLoop
import Kernel.Proofs.ProcessPipeVectorPark
import Kernel.Proofs.ChildVectorWide

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (stateWord roundSlot)
open SlotModel.SysTransition (procWord)
open SlotModel.VectorIO
open RunGuardCold (ParkHandler ParkReturn)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {q : Fin 16} {idle flag : Bool} {first n k j l : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem vectorSelected {s : TraceStates} {i : Fin 16} {t : Nat} {o : StepObs}
    (tree : UserState.Tree a.cpu.external i) (start : s j = a) (lo : j ≤ t)
    (record : ∀ k z, ChildVector.Original i z a →
      ChildVector.WriteSource i k z j a t (s t) (s (t+1)) o)
    (rise : ChildRow.word s q t 16 < ChildRow.word s q (t+1) 16) :
    ChildVector.selected16 a.cpu.external i (view a).regs[6] q true := by
  let z := { a with cpu := { a.cpu with
    GPR := Vector.set (Vector.set a.cpu.GPR 6 (view a).regs[2]) 2 (view a).regs[1] } }
  have orig : ChildVector.Original i z a := by
    refine ⟨?_,?_,tree,Frame.refl _⟩
    · dsimp only [z]
      rw [Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_self]
    dsimp only [z]
    rw [Vector.getElem_set_self]
  let f := fun v => if v = t+2 then z else s v
  have eq (v : Nat) (h : v ≤ t+1) : f v = s v := by
    simp only [f,ite_eq_right (show v ≠ t+2 by omega)]
  have change : ChildData.word f q (t+1) 16 ≠ ChildData.word f q t 16 := by
    unfold ChildData.word
    rw [eq (t+1) (Nat.le_refl _),eq t (by omega)]
    exact Nat.ne_of_gt rise
  exact (record (t+2) z orig f (by simp [f]) ((eq j (by omega)).trans start)
    (eq t (by omega)) (eq (t+1) (Nat.le_refl _)) q change).2.1

theorem Exclusive.vector (old : Exclusive x q) (run : stateWord x.cpu.external 1 = 1)
    (channels : ParkChannels) (reads : ProcessPipeVector.Rows.Read true)
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (num : procWord (roundSlot first n) x.cpu.external 14 = 2 ∨
      procWord (roundSlot first n) x.cpu.external 14 = 3)
    (le : j ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m r y, j < r ∧ r ≤ l ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m r y ∧ Exclusive y q := by
  have kc := SlotModel.SysTransition.parkCode h.facts
  rcases num with read | write
  · rw [read]
    obtain ⟨ready,arg,env,fs,pool⟩ := SlotModel.VectorIO.ParkHandler.readvEntry h read
    obtain ⟨cost,pos,plan⟩ := reads (C := roundSlot first n ≠ 0) (sig := sig) (j := j)
      h.facts.boot.2.1 arg env id ready h.facts.segments fs pool kc
    change Resume.PlanCost e sig (fun t y z o =>
      ProcessPipeVector.Rows.CheckedRows w e sig (roundSlot first n ≠ 0)
        (SlotModel.UserCopy.Bulk.slotStores true (roundSlot first n)) j a t y z o ∧
      ChildVector.ReadSource (roundSlot first n) (view a) t y z o) cost j a _ at plan
    obtain ⟨r,c,lo,hi,span,_,res,code⟩ := ProcessSwitch.byUser plan
      (fun step => step.1.1.1.1.1.priv.1) h.facts.actual h.facts.covered le user
    have base := span.map (Q := SegCheck w e sig (roundSlot first n ≠ 0)
      (SlotModel.UserCopy.Bulk.slotStores true (roundSlot first n)) j a)
      fun _ _ _ _ _ step => step.1.1
    have out := Attributed.readReturn h ready.world base lo res code
    refine ⟨cost,r,c,by omega,hi,out,old.parkIO run channels h out
      (span.map fun _ _ _ _ _ step => step.1.2) ?_⟩
    intro t low high rise
    have step := (span.traced h.facts.actual h.facts.covered).2.2 t low high
    have drop := (step.2 (traceWith e sig b) rfl rfl q (Nat.ne_of_gt rise)).1
    exact (Nat.lt_asymm rise drop).elim
  rw [write]
  obtain ⟨cost,pos,plan⟩ := ChildVector.widePark h write
  obtain ⟨r,c,lo,hi,span,_,out,_⟩ := ProcessSwitch.byUser plan
    (fun step => step.1.1.1.1.1.1.priv.1) h.facts.actual h.facts.covered le user
  refine ⟨cost,r,c,by omega,hi,out,old.parkIO run channels h out
    (span.map fun _ _ _ _ _ step => step.1.1.2) ?_⟩
  intro t low high rise
  have step := (span.traced h.facts.actual h.facts.covered).2.2 t low high
  exact vectorSelected (h.facts.image.slots (roundSlot first n)) h.facts.actual low step.2 rise

theorem retryExclusive (channels : ParkChannels) : RetryExclusive := by
  have reads : ProcessPipeVector.Rows.Read true :=
    Wide.read (ChildRow.scalar (@ChildRow.readCommit _) (@SlotModel.SysRead.Secure.Wide.prefixLookup))
  intro q w e sig b u ret idle first n flag k x l entry run old le user
  obtain ⟨cost,pos,plan⟩ := entry.handler
  obtain ⟨j,a,lo,hi,_,_,_,h⟩ := ProcessSwitch.byUser plan (fun s => s.1.kernel)
    entry.facts.actual entry.facts.covered le user
  have result : ∃ m r y, j < r ∧ r ≤ l ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m r y ∧ Exclusive y q := by
    obtain ⟨_,saved⟩ := h.entry.saved
    have eligible := saved.number
    simp only [Assembly.Slice.RetryNumber,List.mem_cons,List.not_mem_nil,or_false] at eligible
    rcases eligible with nr | nr | nr | nr | nr | nr
    · exact old.scalar run channels h (.inl nr) hi user
    · exact old.scalar run channels h (.inr nr) hi user
    · exact old.vector run channels reads h (.inl nr) hi user
    · exact old.vector run channels reads h (.inr nr) hi user
    · exact old.waitOrPoll h (.inl nr) hi user
    exact old.waitOrPoll h (.inr nr) hi user
  obtain ⟨m,r,y,mid,bound,out,kept⟩ := result
  exact ⟨j,a,m,r,y,by omega,mid,bound,h,out,kept⟩

end Kernel.Proofs.Direct.ChildCreate
