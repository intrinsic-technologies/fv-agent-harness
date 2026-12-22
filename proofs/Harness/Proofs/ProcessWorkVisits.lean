import Harness.Proofs.ProcessWorkVisitsBounds
import Harness.Proofs.ProcessWorkVisitsCalls
import Harness.Proofs.ProcessWorkspacePrefixSpec

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.Harness
open Kernel.Spec.Guarantees
open ProcessToolFiles (mem_fileCalls)
open ProcessSlotTransport (SlotTransportFor)
open JobChannel.HTTPS.Agent.ToolsShared (CPU)

variable {r : KernelRun} {k n i j l : Nat} {f : Frame} {a : Tools.Action}
  {s : CPU} {es : List ResultIO.Event}

namespace Visits

private theorem consumed (fuel : Nat) (raw : JobChannel.Bytes) :
    stream (drain .command fuel raw) <+: raw := by
  induction fuel generalizing raw with
  | zero => exact ⟨raw,rfl⟩
  | succ fuel ih =>
    rw [drain]
    cases h : parse .command raw with
    | invalid | partialFrame => exact ⟨raw,rfl⟩
    | got f tail =>
      obtain ⟨extra,eq⟩ := ih tail
      refine ⟨extra,?_⟩
      change (f.bytes ++ stream (drain .command fuel tail)) ++ extra = raw
      rw [List.append_assoc,eq]
      exact (parse_exact h).2.symm

theorem current_before (now : ToolIO.Current r k j i f) (le : l ≤ j)
    (ranked : (ToolIO.frames r k (l-k)).length = i+1) : ToolIO.Current r k l i f := by
  have sub := Nat.sub_le_sub_right le k
  have eq := (ProcessTools.frames_mono r k sub).eq_of_length (ranked.trans now.1.symm)
  have pre : stream (ToolIO.frames r k (l-k)) <+: Pipes.taken r k (l-k) .command :=
    consumed _ _
  have more := (Pipes.longer sub r k .command).2
  rw [now.2.2,← eq] at more
  exact ⟨ranked,by rw [eq]; exact now.2.1,more.eq_of_length
    (Nat.le_antisymm more.length_le pre.length_le)⟩

theorem initial (parent : ParentOnly r k n i) (past : ProcessResults.Past r k j i f [])
    (bound : j ≤ k+n) : rows r k (j-k) (i+1) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨h,p⟩ hit
  obtain rfl := parent (earlier (by omega) hit)
  obtain ⟨member,ranked⟩ := mem_rows.mp hit
  obtain ⟨lo,hi,call,_⟩ := mem_fileCalls.mp member
  have low := past.lo
  have lt : h < j := by omega
  have cur := current_before past.current (Nat.le_of_lt lt) ranked
  obtain ⟨e,empty,_⟩ := past.calls.2.2 h ⟨lo,lt,cur,call⟩
  exact List.not_mem_nil empty

variable {start : Nat} {origin : CPU}

theorem Here.finish {result : Bool × JobChannel.Bytes}
    (h : Here r k n i f a es j s) (w : Walk r k n i)
    (done : Epilogues r k n i f a start origin) (direct : a.tool ≠ .run)
    (lo : start ≤ j) (out : ProcessResults.Output origin s result) :
    rows r k n (i+1) = eventRows es := by
  have no : ∀ b p, j ≤ b → b < k+n → (b,p) ∉ rows r k n (i+1) := by
    intro b p le hi hit
    obtain rfl := w.parent hit
    obtain ⟨member,ranked⟩ := mem_rows.mp hit
    obtain ⟨_,_,call,_,file⟩ := mem_fileCalls.mp member
    exact done direct lo h.bound h.active h.past h.accepted out b le hi call file ranked
  have eq := rows_same h.past.lo h.bound (Nat.le_refl _) no
  rw [Nat.add_sub_cancel_left] at eq
  exact eq.trans h.exactRows

theorem session (w : Walk r k n i)
    (pv : ToolsView r k n)
    (done : Epilogues r k n i f a start origin) (direct : a.tool ≠ .run) :
    Session r k n i f a (fun es j s => start ≤ j ∧ Here r k n i f a es j s) origin where
  past := fun {_ _ _} h => h.2.past
  accepted := fun {_ _ _} h => h.2.accepted
  bound := fun {_ _ _} h => h.2.bound
  here := fun {_ _ _} h => h.2.active.toSample
  route := by
    intro es j s t h path
    rcases h.2.route w path with stop | ⟨l,le,there⟩
    · exact .inl stop
    exact .inr ⟨l,le,Nat.le_trans h.1 le,there⟩
  resume := by
    intro es j s pc h req file
    rcases h.2.resume w pv req
        (fun u lo hi now => file u lo hi ⟨Nat.le_trans h.1 lo,now⟩) with
      stop | ⟨u,lo,hi,now,call,after⟩
    · exact .inl stop
    have low := Nat.le_trans h.1 lo
    refine .inr ⟨u,lo,hi,⟨low,now⟩,call,?_⟩
    rcases after with stop | ⟨l,t,res,there⟩
    · exact .inl stop
    exact .inr ⟨l,t,res,Nat.le_trans low (Nat.le_of_lt res.next.order),there⟩
  finish := fun {_ _ _ _} h out => h.2.finish w done direct h.1 out

theorem demanded (parent : ParentOnly r k n i) (seen : (ToolIO.frames r k n)[i]? = some f)
    (prepare : Tools.prepare f = some a) (entries : Entries r k n)
    (more : ¬ Stopped r k n i []) :
    ∃ j s, Here r k n i f a [] j s ∧ ProcessResults.Entry s f a ∧
      Epilogues r k n i f a j s := by
  have demand : i+1 < (ToolIO.frames r k n).length ∨
      ∃ h, k ≤ h ∧ h < k+n ∧ (ToolIO.frames r k (h-k)).length = i+1 ∧
        ProcessView.Call large r.state 1 h ∧ ToolIO.FileNumber (r.state h) 1 := by
    by_cases next : i+1 < (ToolIO.frames r k n).length
    · exact .inl next
    right
    apply Classical.byContradiction
    intro no
    apply more
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_,next⟩
    rintro ⟨h,p⟩ hit
    obtain rfl := parent hit
    obtain ⟨member,ranked⟩ := mem_rows.mp hit
    obtain ⟨lo,hi,call,_,file⟩ := mem_fileCalls.mp member
    exact no ⟨h,lo,hi,ranked,call,file⟩
  obtain ⟨j,s,bound,active,past,accepted,entry,done⟩ := entries i f a seen prepare demand
  exact ⟨j,s,⟨past,accepted,bound,active,initial parent past bound⟩,entry,done⟩

end Visits

theorem directVisits {forms : ProcessTools.Forms} (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (sim : SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (children : ProcessWorkRun.ChildCalls r k n) (entries : Entries r k n) :
    DirectVisits r k n := by
  intro i f a seen prepare direct
  by_cases stop : Stopped r k n i []
  · exact .inl stop
  have parent : Visits.ParentOnly r k n i := Visits.parentOnly children seen prepare direct
  obtain ⟨j,s,here,entry,done⟩ := Visits.demanded parent seen prepare entries stop
  obtain ⟨who,hist,_⟩ := pv.pipes
  have walk : Visits.Walk r k n i :=
    ⟨kernel,cov,parent,⟨who,ProcessTools.command_issues kernel cov hist⟩,
      ProcessTools.follows_pinned kernel cov pv sim sites⟩
  exact .inr ⟨_,j,s,Visits.session walk pv done direct,⟨Nat.le_refl _,here⟩,entry⟩

theorem directForPrefix {forms : ProcessTools.Forms} (kernel : Kernel)
    (view : AfterStart ToolsView)
    (sim : SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (children : ForPrefix ProcessWorkRun.ChildCalls)
    (entries : ForPrefix Entries) : ForPrefix DirectVisits := by
  intro r ed pinned k n first cov prior two
  exact directVisits kernel cov (view r ed pinned k n first cov) sim sites
    (children r ed pinned k n first cov prior two) (entries r ed pinned k n first cov prior two)

end Harness.Proofs.ProcessWorkspace
