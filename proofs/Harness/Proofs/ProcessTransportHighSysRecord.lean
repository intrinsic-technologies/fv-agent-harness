import Harness.Proofs.ProcessTransportHighSysRecordSpec
import Harness.Proofs.ProcessTransportHighSysReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

private theorem sameSource {s : Slot.CPU} {bs xs : Bytes} (len : bs.length = xs.length)
    (left : Resident s.external (gpr s 6) bs) (right : Resident s.external (gpr s 6) xs) :
    bs = xs := by
  apply List.ext_getElem len
  intro i li ri
  exact Option.some.inj ((left i li).symm.trans (right i ri))

theorem writeRecord : WriteRecord := by
  intro r k n i m p s b bs hor first view req wr back
  obtain ⟨j,retry,entry,ret⟩ := back.issue
  have order := retry.order
  have lt := ret.next.order
  have top := back.bound
  obtain ⟨who,hist,pipe⟩ := view.pipes
  have prior : History r k j := fun u lo hi => back.history u lo (by omega)
  have ep := req.endpoint hor first (by omega) prior retry.here entry.call
  have num : nr r.state j = scalar (isWrite p) := by
    rw [req.numberAt retry.here]
    cases p <;> rfl
  have res := pipe 0 j (k+m) _ _ (by omega) (by omega) entry.call ret.next num ep
  obtain ⟨xs,rc,mark⟩ := receiptAt req retry.here res
  have size := back.trap.size
  rw [back.result,← rc.size] at size
  have span : Window.Span Slot.pages (gpr s 6).toNat xs.length :=
    fun i hi => req.span i (Nat.lt_of_lt_of_le hi rc.length)
  have send := req.number.trans wr
  have eq := sameSource (s := s) size (back.trap.sent send)
    (resident retry.here span (rc.sent send))
  have out : isWrite p = true := by rw [isWrite,wr]; decide
  have chan : channel p = Pipes.index .reply := by rw [channel,out]; rfl
  rw [Recorded,out,chan,← eq] at mark
  refine ⟨who,?_,j,retry,ret,mark⟩
  rw [Nat.add_sub_cancel_left] at hist
  exact hist

theorem pendingWrite : PendingWrite := by
  intro r k start j u p s xs offered req wr retry origin src count
  have num := req.numberAt retry.here
  rw [wr] at num
  have copy := (origin.operation.resolve_right (by rw [num]; decide)).2
  have ptr : gpr s 6 = (r.state j).cpu.GPR[6] := retry.here.agree.regs.gpr ⟨6,by decide⟩
  have cnt : gpr s 2 = (r.state j).cpu.GPR[2] := retry.here.agree.regs.gpr ⟨2,by decide⟩
  change xs.length = min (r.state j).cpu.GPR[2].toNat Rings.capacity ∧
    BytesAt (r.state j) 0 (r.state j).cpu.GPR[6].toNat xs at copy
  rw [← ptr,← cnt] at copy
  have le := Nat.le_trans (Nat.le_of_eq copy.1) (Nat.min_le_left ..)
  have span : Window.Span Slot.pages (gpr s 6).toNat xs.length :=
    fun i hi => req.span i (Nat.lt_of_lt_of_le hi le)
  have eq : xs = offered.take xs.length := sameSource (s := s)
    (by rw [List.length_take,Nat.min_eq_left (Nat.le_trans le count)])
    (resident retry.here span copy.2) (src.take _)
  rw [eq]
  exact List.take_prefix _ _

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
