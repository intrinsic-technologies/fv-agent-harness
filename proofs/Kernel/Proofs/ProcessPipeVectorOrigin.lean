import Kernel.Proofs.ProcessPipeVector

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {s : TraceStates} {i : Slot} {k j t : Nat} {p : Rings.Pipe} {wr : Bool}
  {data : List UInt8} {x y : View} {o : StepObs} {a c : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem allocatedAtIssue (first : FirstUser s k) (top : Transport.initialTopology link s k)
    (lo : k ≤ j) (hi : j ≤ t) (commit : Commit s k t p wr data) :
    Transport.bootPipe link s j p.val := by
  refine ⟨p.isLt,k,lo,first,?_⟩
  intro u lower upper
  rcases Nat.eq_or_lt_of_le lower with rfl | lt
  · exact (top.2.2.2.2.1 p).1
  have live := ProcessRings.live_mono (m := u-k-1+1) (by omega) commit.2.1
  have allocated := live.2
  unfold Rings.allocated at allocated
  rw [show k + (u-k-1+1) = u by omega,show Rings.base p = Transport.pipeAddr link p.val by
    unfold Rings.base Transport.pipeAddr
    rw [Nat.mul_comm]] at allocated
  exact eq_of_beq allocated

theorem origin : Origin := by
  intro s i k j t p write wr data x o first top lo hi call number bal fd back away pidEq hit commit
  obtain ⟨rfl,sel⟩ := hit s rfl rfl k p wr data commit
  rw [fd] at sel
  exact ⟨⟨lo,hi⟩,call,endpointOfSelected (allocatedAtIssue first top lo (Nat.le_of_lt hi) commit) bal
    (back p sel),away,pidEq,.inr number⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem direction (commit : Commit s k t p wr data) :
    if wr then Rings.count s t p < Rings.count s (t+1) p
    else Rings.count s (t+1) p < Rings.count s t p := by
  have h := transferOrder commit.2
  rwa [show k + (t-k+1) = t+1 by have := commit.1; omega,Nat.add_sub_of_le commit.1] at h

omit [Kernel.Proofs.NetworkConfig] in
theorem different (commit : Commit s k t p wr data) :
    Rings.count s (t+1) p ≠ Rings.count s t p := by
  have h := direction commit
  split at h <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem selectedBack (ch : FsRun.SameChannels x.ram y.ram)
    (fd : y.regs[6] = x.regs[6]) (sel : selected y.ram i y.regs[6] p wr) :
    selected x.ram i x.regs[6] p wr := by
  obtain ⟨d,q,num,slot,tag,obj⟩ := sel
  refine ⟨d,q,fd.symm.trans num,?_,?_,?_⟩
  · rw [FsRun.slot_read,FsRun.fd_low,ch.fd,← FsRun.fd_low,← FsRun.slot_read]
    exact slot
  · apply BitVec.eq_of_toNat_eq
    rw [(fields x.ram q).1,ch.kind q,← (fields y.ram q).1,tag]
  · rw [(fields x.ram q).2,ch.obj q,← (fields y.ram q).2,obj]

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.outer (ch : FsRun.SameChannels x.ram y.ram)
    (fd : y.regs[6] = x.regs[6]) (source : Source i y wr t a c o) :
    Source i x wr t a c o := by
  intro s pre post k q v bytes commit
  obtain ⟨eq,sel⟩ := source s pre post k q v bytes commit
  exact ⟨eq,selectedBack ch fd sel⟩

end Kernel.Proofs.Direct.ProcessPipeVector
