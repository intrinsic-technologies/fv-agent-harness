import Harness.Proofs.ProcessToolsMainChannels
import Harness.Proofs.ProcessToolsRunSession
import Harness.Proofs.ProcessWorkVisitsBounds
import Harness.Proofs.ProcessWorkVisitsRows
import Harness.Proofs.ProcessWorkOpenCloseSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call)
open Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared (CPU)
open _root_.JobChannel.Harness
open ProcessResults (Past)
open Harness.Proofs.ProcessWorkspace (Epilogues Entries Rejected ScratchClose)
open Harness.Proofs.ProcessWorkRun (ChildCalls)
open Harness.Proofs.ProcessToolFiles (mem_fileCalls)

variable {r : KernelRun} {k n i j h pc : Nat} {P : RunCondition} {origin s : CPU}
    {f : Frame} {a : Tools.Action} {es : List ResultIO.Event}

structure AtEntry (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (j : Nat) (origin : CPU) : Prop where
  active : Active r j 1 origin
  past : Past r k j i f []
  accepted : ToolIO.Accepted r k j i f a
  entry : ProcessResults.Entry origin f a
  finish : Channels r k (k+n) → Epilogues r k n i f a j origin

def Entered (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action) : Prop :=
  ∃ j origin, j ≤ k+n ∧ AtEntry r k n i f a j origin

structure Observed (P : RunCondition) (r : KernelRun) (k n h : Nat) : Prop where
  parent : ParentCall r k h
  close : ProcessView.nr r.state h = 5 → 2 ≤ (r.state h).cpu.GPR[7].toNat
  file : ToolIO.FileNumber (r.state h) 1 → ∀ d, (ToolIO.frames r k (h-k)).length = d+1 →
    ∃ g b, ToolIO.Accepted r k h d g b ∧ Entered r k n d g b
  run : ProcessView.nr r.state h ∈ [22,27] ∨
      ToolIO.FileNumber (r.state h) 1 ∧ RunRank r k n h →
    ∃ d g b start prev u, RunRecord P r k n d g b start prev h u

theorem Observed.setup (parent : ParentCall r k h)
    (close : ProcessView.nr r.state h = 5 → 2 ≤ (r.state h).cpu.GPR[7].toNat)
    (empty : Pipes.taken r k (h-k) .command = []) : Observed P r k n h := by
  have noFrame : ∀ d, (ToolIO.frames r k (h-k)).length ≠ d+1 := by
    intro d
    unfold ToolIO.frames
    rw [empty]
    exact Nat.zero_ne_add_one d
  refine ⟨parent,close,fun _ d eq => (noFrame d eq).elim,?_⟩
  rintro (which | ⟨_,d,_,_,rank,_⟩)
  · obtain ⟨d,_,_,seen,_⟩ := parent.running which
    exact (noFrame d seen.1.1).elim
  · exact (noFrame d rank).elim

theorem Observed.main (parent : ParentCall r k h) (op : ProcessView.nr r.state h ∈ [0,1,25])
    (noFile : ¬ ToolIO.FileNumber (r.state h) 1) : Observed P r k n h := by
  have limits : ∀ x ∈ ([0,1,25] : List Nat), x ≠ 5 ∧ x ∉ [22,27] := by decide
  obtain ⟨close,ordinary⟩ := limits _ op
  exact ⟨parent,fun eq => (close eq).elim,fun file => (noFile file).elim,
    fun which => (noFile (which.resolve_left ordinary).1).elim⟩

theorem Observed.command (start : AtEntry r k n i f a j origin)
    (argv : ArgvWords origin.external) (lo : j ≤ h) (hi : h < k+n)
    (active : Active r h 1 s) (past : Past r k h i f es)
    (accepted : ToolIO.Accepted r k h i f a) (request : ProcessResults.Request s pc)
    (issue : Issued r 1 h s) (safe : SafeRequest r h a)
    (extra : a.tool = .run → P r k n i f a origin es h s) : Observed P r k n h := by
  refine ⟨safe.classify request active issue accepted,safe.close,?_,?_⟩
  · intro _ d rank
    have same := Nat.succ.inj (rank.symm.trans past.current.1)
    subst d
    exact ⟨f,a,accepted,j,origin,Nat.le_trans lo (Nat.le_of_lt hi),start⟩
  intro which
  have run : a.tool = .run := by
    rcases which with nr | ⟨_,d,g,b,rank,seen,prepared,tool⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at nr
      exact nr.elim (fun eq => (safe.fork eq).1) (fun eq => (safe.pipe eq).1)
    have same := Nat.succ.inj (rank.symm.trans past.current.1)
    subst d
    have frame := Option.some.inj ((current_at_cut past.current (Nat.le_of_lt hi)).symm.trans seen)
    subst g
    have action := Option.some.inj (accepted.2.1.symm.trans prepared)
    subst b
    exact tool
  exact ⟨i,f,a,origin,es,s,run,start.entry,argv,
    ⟨j,lo,start.active,start.past,start.accepted⟩,active,past,accepted,issue,extra run⟩

def ParentHistory (P : RunCondition) (r : KernelRun) (k n : Nat) : Prop :=
  ∀ h, k ≤ h → h < k+n → Call large r.state 1 h → Observed P r k n h

theorem ParentHistory.channels (history : ParentHistory P r k n) : Channels r k (k+n) := by
  intro h lo hi call
  have obs := history h lo hi call
  exact ⟨obs.parent,obs.close⟩

theorem ParentHistory.projections (history : ParentHistory P r k n) :
    ParentClasses r k n ∧ ScratchClose r k n ∧ RunProof P r k n := by
  refine ⟨fun h lo hi call => (history h lo hi call).parent,?_,
    fun h lo hi call => (history h lo hi call).run⟩
  intro j _ hi _ _ _ h lower lt call
  exact (history h lower (Nat.lt_trans lt hi) call).close

theorem ParentHistory.rejected (history : ParentHistory P r k n)
    (children : ChildCalls r k n) : Rejected r k n := by
  intro i f seen bad
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨h,p⟩ hit
  obtain ⟨member,rank⟩ := Harness.Proofs.ProcessWorkspace.Visits.mem_rows.mp hit
  obtain ⟨lo,hi,call,_,file⟩ := mem_fileCalls.mp member
  have issued : ∃ g b, ToolIO.Accepted r k h i g b := by
    by_cases parent : p = 1
    · subst p
      obtain ⟨g,b,active,_⟩ := (history h lo hi call).file file i rank
      exact ⟨g,b,active⟩
    obtain ⟨d,g,b,active,_⟩ := children member parent
    have same := Nat.succ.inj (rank.symm.trans active.1.1)
    subst d
    exact ⟨g,b,active⟩
  obtain ⟨g,b,active⟩ := issued
  have frame := Option.some.inj ((current_at_cut active.1 (Nat.le_of_lt hi)).symm.trans seen)
  subst g
  cases bad.symm.trans active.2.1

theorem ParentHistory.entries (history : ParentHistory P r k n)
    (earlier : ∀ i f a, (ToolIO.frames r k n)[i]? = some f → Tools.prepare f = some a →
      i+1 < (ToolIO.frames r k n).length → Entered r k n i f a) : Entries r k n := by
  intro i f a seen ready which
  have found : Entered r k n i f a := by
    rcases which with later | ⟨h,lo,hi,rank,call,file⟩
    · exact earlier i f a seen ready later
    obtain ⟨g,b,accepted,start⟩ := (history h lo hi call).file file i rank
    have frame := Option.some.inj ((current_at_cut accepted.1 (Nat.le_of_lt hi)).symm.trans seen)
    subst g
    have action := Option.some.inj (accepted.2.1.symm.trans ready)
    subst b
    exact start
  obtain ⟨j,s,hi,entry⟩ := found
  exact ⟨j,s,hi,entry.active,entry.past,entry.accepted,entry.entry,entry.finish history.channels⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
