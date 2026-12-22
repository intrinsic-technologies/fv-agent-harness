import Harness.Proofs.HighMainWriteJournalSpec
import Harness.Proofs.ProcessTransportHighWritesSpec
import Harness.Proofs.ProcessTransportHighSysQuietSpec
import Harness.Proofs.ProcessTransportHighSysWriteSpec
import Harness.Proofs.ProcessServiceCallsPost

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.Write

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open Kernel.Spec.Guarantees.ProcessView (nr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Receipt (r : KernelRun) (k n m : Nat) (out : Bytes) : Prop where
  quiet : JournalQuiet r (k+n) (k+m)
  reads : WriteNoRead r (k+n) (k+m)
  sent : Pipes.sent r k m .reply = Pipes.sent r k n .reply ++ out

variable {r : KernelRun} {k n i j m t : Nat} {s b : Slot.CPU}
    {p : Code.Port} {xs ys bs : Bytes}

theorem joinQuiet (left : JournalQuiet r i j) (right : JournalQuiet r j m) :
    JournalQuiet r i m := by
  intro u lo hi
  rcases Nat.lt_or_ge u j with lt | ge
  · exact left u lo lt
  · exact right u ge hi

theorem Receipt.join (left : Receipt r k n i xs) (right : Receipt r k i m ys) :
    Receipt r k n m (xs ++ ys) := by
  refine ⟨joinQuiet left.quiet right.quiet,?_,by rw [right.sent,left.sent,List.append_assoc]⟩
  intro u lo hi call
  rcases Nat.lt_or_ge u (k+i) with lt | ge
  · exact left.reads u lo lt call
  · exact right.reads u ge hi call

theorem Receipt.emptyLeft (left : Receipt r k n i []) (right : Receipt r k i m ys) :
    Receipt r k n m ys :=
  left.join right

theorem Receipt.emptyRight (left : Receipt r k n i xs) (right : Receipt r k i m []) :
    Receipt r k n m xs := by
  simpa only [List.append_nil] using left.join right

theorem Receipt.unchanged (recpt : Receipt r k n m []) :
    Pipes.sent r k m .reply = Pipes.sent r k n .reply := by
  rw [recpt.sent,List.append_nil]

theorem Receipt.untilCut (recpt : Receipt r k n (t-k) xs) (le : k ≤ t) :
    JournalQuiet r (k+n) t := by
  have quiet := recpt.quiet
  rw [Nat.add_sub_of_le le] at quiet
  exact quiet

theorem Receipt.path (writes : HighSys.Writes) (run : Run r k t)
    (src : Boundary r (k+n) s) (le : n ≤ m) (bound : k+m ≤ t)
    (quiet : JournalQuiet r (k+n) (k+m)) (calls : PostCalls r (k+n) (k+m)) :
    Receipt r k n m [] := by
  have excluded (j : Nat) (lo : k+n ≤ j) (hi : j < k+m)
      (call : Kernel.Spec.Guarantees.ProcessView.Call _root_.Harness.Spec.Runtime.large r.state 0 j) :
      32 ≤ nr r.state j := by
    have valid := calls j lo hi call
    simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
    omega
  refine ⟨quiet,fun j lo hi call => by have := excluded j lo hi call; omega,?_⟩
  rw [List.append_nil]
  exact writes.quiet run.horizon run.view src.user le bound
    (fun j lo hi call => by have := excluded j lo hi call; omega)

theorem Receipt.cut (writes : HighSys.Writes) (run : Run r k t)
    (src : Boundary r (k+n) s) (bound : k+n ≤ t)
    (quiet : JournalQuiet r (k+n) t) (calls : PostCalls r (k+n) t) :
    Receipt r k n (t-k) [] := by
  apply Receipt.path (m := t-k) writes run src (by omega) (by omega)
  · rw [Nat.add_sub_of_le (by omega : k ≤ t)]; exact quiet
  · rw [Nat.add_sub_of_le (by omega : k ≤ t)]; exact calls

theorem Receipt.stopped (writes : HighSys.Writes) (halt : HighSys.StoppedQuiet)
    (noRead : HighSys.WriteQuiet) (run : Run r k t) (src : Boundary r (k+n) s)
    (req : HighSys.Request p s) (wr : p.fd = 1) (stop : HighSys.Stopped r (k+n) t s)
    (data : Resident s.external (gpr s 6) xs) (size : (gpr s 2).toNat ≤ xs.length) :
    ∃ out, Receipt r k n (t-k) out ∧ out <+: xs := by
  obtain ⟨out,sent,pre⟩ := writes.stopped run.horizon run.view src.user req wr stop data size
  have quiet := halt stop run.horizon req
  obtain ⟨j,hi,retry,gap⟩ := stop
  have lo := retry.order
  have endAt := Nat.add_sub_of_le (by omega : k ≤ t)
  refine ⟨out,⟨?_,?_,sent⟩,pre⟩
  · rw [endAt]; exact quiet
  · rw [endAt]; exact noRead req wr retry gap

theorem Receipt.returned (writes : HighSys.Writes) (back : HighSys.ReturnedQuiet)
    (noRead : HighSys.WriteQuiet) (run : Run r k t) (src : Boundary r (k+n) s)
    (req : HighSys.Request p s) (wr : p.fd = 1)
    (ret : HighSys.Returned r k (k+n) t (k+m) p s b bs) :
    Receipt r k n m bs := by
  obtain ⟨_,retry,_,resumed⟩ := ret.issue
  exact ⟨back ret run.horizon req,noRead req wr retry resumed.next.away,
    writes.returned run.horizon run.first run.view src.user req wr ret⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.Write
