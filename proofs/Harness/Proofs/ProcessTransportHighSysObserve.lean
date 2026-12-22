import Harness.Proofs.ProcessTransportHighSysObserveSpec
import Harness.Proofs.ProcessTransportHighSysReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k start j l t : Nat} {s b : Slot.CPU} {p : Code.Port}
  {bs xs : Bytes}

theorem Returned.bytes (back : Returned r k start t l p s b bs) (req : Request p s)
    (read : p.fd = 0) (rc : Receipt r j l s xs) : bs = xs := by
  have size := back.trap.size
  rw [back.result,← rc.size] at size
  have num := req.number.trans read
  have left := back.trap.resume.supplied num
  rw [← back.trap.size,List.take_length] at left
  have right := rc.read
  rw [deposit,ite_eq_left num] at right
  have span : Window.Span Slot.pages (gpr s 6).toNat xs.length :=
    fun i hi => req.span i (Nat.lt_of_lt_of_le hi rc.length)
  have got := resident back.here span right
  apply List.ext_getElem size
  intro i li ri
  exact Option.some.inj ((left i li).symm.trans (got i ri))

theorem readTaken : ReadTakenFromJournal := by
  intro quiet read empty r k n i m p s b bs hor first view user req input back
  obtain ⟨j,retry,entry,ret⟩ := back.issue
  have order := retry.order
  have lt := ret.next.order
  have top := back.bound
  obtain ⟨who,hist,pipe⟩ := view.pipes
  rw [Nat.add_sub_cancel_left] at hist
  have before : Pipes.taken r k (j-k) .request = Pipes.taken r k i .request := by
    apply quiet (i := i) (l := j-k) hor.kernel hor.cov hist (by omega) (by omega) user
    intro u lo hi call
    exact ((retry.prior u lo (by omega) ⟨call.1,call.2.1⟩).2 call).elim
  have prior : History r k j := fun u lo hi => back.history u lo (by omega)
  have ep := req.endpoint hor first (by omega) prior retry.here entry.call
  have num : nr r.state j = scalar (isWrite p) := by
    rw [req.numberAt retry.here]
    cases p <;> rfl
  have res := pipe 0 j (k+m) _ _ (by omega) (by omega) entry.call ret.next num ep
  obtain ⟨xs,rc,mark⟩ := receiptAt req retry.here res
  obtain rfl := back.bytes req input rc
  have wr : isWrite p = false := by rw [isWrite,input]; decide
  have chan : channel p = Pipes.index .request := by rw [channel,wr]; rfl
  rw [Recorded,wr,chan] at mark
  rw [wr] at num
  rcases mark with ⟨rfl,no⟩ | ⟨u,lo,hi,commit,issue⟩
  · have same := empty hor.kernel hor.cov hist ret.next top no
    rw [Nat.add_sub_cancel_left,before] at same
    rw [List.append_nil]
    exact same
  · have next := read hor.kernel hor.cov hist ret.next top num lo hi commit issue
    rw [Nat.add_sub_cancel_left,before] at next
    exact next

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
