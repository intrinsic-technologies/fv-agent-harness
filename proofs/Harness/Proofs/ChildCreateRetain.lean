import Harness.Proofs.ChildCreateRetainSpec
import Harness.Proofs.ProcessDisclosureVisits
import Harness.Proofs.ProcessResultsCalls

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open JobChannel.Harness JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n j : Nat} {row : Row} {first fork shut last : Event}
    {es : List Event}

theorem Visits.between (visits : Visits r k n (first :: (es ++ [last])))
    (lo : first.resume ≤ j) (hi : j < last.issue)
    (call : Transport.entered Harness.Spec.Runtime.large r.state j 1) :
    ∃ e ∈ es, e.issue = j := by
  obtain ⟨i,f,stop,tail,_,calls⟩ := visits
  have fst : first ∈ first :: (es ++ [last]) := .head _
  have fin : last ∈ first :: (es ++ [last]) :=
    List.mem_cons_of_mem first (List.mem_append_right es (List.Mem.head _))
  obtain ⟨⟨start,_,cur,_⟩,left,_⟩ := calls.2.1 first (List.mem_append_left tail fst)
  obtain ⟨⟨_,endAt,cur',_⟩,right,_⟩ := calls.2.1 last (List.mem_append_left tail fin)
  have lower := Nat.le_trans (Nat.le_of_lt left.order) lo
  have eq := ProcessResults.same_command cur cur' (Nat.le_trans lower (Nat.le_of_lt hi))
  have before := (Pipes.longer (show first.issue-k ≤ j-k by omega) r k .command).2
  have after := (Pipes.longer (show j-k ≤ last.issue-k by omega) r k .command).2.length_le
  rw [← eq] at after
  have current := ProcessTools.current_later cur (l := j) (before.eq_of_length_le after).symm
  obtain ⟨e,mem,atJ⟩ := calls.2.2 j ⟨Nat.le_trans start lower,
    Nat.lt_trans hi endAt,current,call⟩
  rcases List.mem_append.mp mem with inside | later
  · rcases List.mem_cons.mp inside with rfl | rest
    · have := left.order
      omega
    rcases List.mem_append.mp rest with early | final
    · exact ⟨e,early,atJ⟩
    have same := List.mem_singleton.mp final
    rw [same] at atJ
    omega
  have late := (List.pairwise_append.mp calls.1).2.2 last fin e later
  have := right.order
  omega

private theorem readerCalls (visits : Visits r k n (first :: fork :: shut :: (es ++ [last])))
    (file : FileCall r k fork (.fork 0)) (nr : shut.nr r = 5) (fd : shut.fd r = 3)
    (pump : Pump r es) (lo : first.resume ≤ j) (hi : j < last.issue)
    (call : Transport.entered Harness.Spec.Runtime.large r.state j 1) :
    KeepsSlot r 2 j := by
  obtain ⟨e,mem,rfl⟩ := Visits.between (es := fork :: shut :: es) visits lo hi call
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inl file.1.1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr (.inr (.inr ⟨nr,fun eq => absurd (fd.symm.trans eq) (by decide)⟩))
  rcases pump e mem with read | poll
  · exact .inr (.inl read.1)
  exact .inr (.inr (.inl poll))

private theorem readerUse (retain : SlotRetention r k n)
    (visits : Visits r k n (first :: fork :: shut :: (es ++ [last])))
    (pipe : PipeCall r first) (free : FreePair r first.issue) (made : Created r first row)
    (file : FileCall r k fork (.fork 0)) (nr : shut.nr r = 5) (fd : shut.fd r = 3)
    (pump : Pump r es) (e : Event) (visit : Visit r k n e)
    (lo : first.resume ≤ e.issue) (hi : e.issue ≤ last.issue) :
    PipeEnd r e.issue 1 2 row false :=
  retain first row e false (visits.visit (.head _)) pipe free made visit lo fun _ low high call =>
    readerCalls visits file nr fd pump low (Nat.lt_of_lt_of_le high hi) call

theorem retainOfSlots (retain : SlotRetention r k n) : Retain r k n := by
  intro row first fork shut es last win
  have use := readerUse retain win.visits win.pipe win.free win.created win.forked
    win.shutNr win.shutFd win.pump
  refine ⟨⟨win.shutNr,win.shutFd,?_⟩,⟨win.closeNr,win.closeFd,?_⟩,?_⟩
  · change PipeEnd r shut.issue 1 (shut.fd r) row true
    rw [win.shutFd]
    have cut : Visits r k n [first,fork,shut] := by
      obtain ⟨i,f,j,tail,bound,calls⟩ := win.visits
      exact ⟨i,f,j,(es ++ [last]) ++ tail,bound,calls⟩
    apply retain first row shut true (cut.visit (.head _)) win.pipe win.free win.created
      (cut.visit (by simp)) ((List.pairwise_cons.mp cut.ordered).1 shut (by simp))
    intro j lo hi call
    obtain ⟨e,mem,rfl⟩ := Visits.between (es := [fork]) (last := shut) cut lo hi call
    obtain rfl := List.mem_singleton.mp mem
    exact .inl win.forked.1.1
  · change PipeEnd r last.issue 1 (last.fd r) row false
    rw [win.closeFd]
    exact use last (win.visits.visit (by simp)) win.within.1 (Nat.le_refl _)
  intro e mem read
  obtain ⟨lo,lt,hi⟩ := win.within.2 e mem
  have visit := win.visits.visit (.tail _ (.tail _ (.tail _ (List.mem_append_left [last] mem))))
  exact ⟨read.1,read.2.1,read.2.2,use e visit lo (Nat.le_trans (Nat.le_of_lt lt) hi)⟩

theorem prefixReadsOfSlots (retain : SlotRetention r k n) : PrefixReads r k n := by
  intro row first fork shut es e visits pipe free made file nr fd pump read
  have lo := (List.pairwise_cons.mp visits.ordered).1 e (by simp)
  exact ⟨read.1,read.2.1,read.2.2,readerUse retain visits pipe free made file nr fd pump
    e (visits.visit (by simp)) lo (Nat.le_refl _)⟩

theorem retainedReads : RetainedReads :=
  fun keep => ⟨fun r ed run t cov => retainOfSlots (keep r ed run t cov),
    fun r ed run t cov => prefixReadsOfSlots (keep r ed run t cov)⟩

end Harness.Proofs.ProcessDisclosure.Capture
