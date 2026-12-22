import Harness.Proofs.ProcessTransportConnectDestinationSteps
import Harness.Proofs.ProcessTransportConnectMac

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem setupFromSteps {s : Slot.CPU} {mac : Bytes}
    (p : Setup.State s 0x1519) (access : GlobalAccess s)
    (src : Resident s.external accessAddr mac) (len : mac.length = 6) :
    ∃ c u, SetupLink s c ∧ Setup.Saved s c ∧ Setup.State c 0x1559 ∧
      Pushed c u 0x27d (pcAt 0x155e) ∧ Retry.SetupEntry u mac := by
  obtain ⟨other,h,sz⟩ := p.access.mac
  have first : ByteSource s accessAddr mac := ⟨fun i hi => h.read i (by omega),src⟩
  obtain ⟨a,pa,wa,da,ptr,fields⟩ := destinationSteps p
  have data := da.delta.start.mac first len
  obtain ⟨b,pb,wb,db,base,layout,bytes⟩ := macSteps pa ptr fields data len
  obtain ⟨c,pc,gc,lc⟩ := configEdit (op := op1556 p.wide) pb.here.start 0x1559 7 (gpr b 15)
    (pinned1556 p.wide) pb.rip rfl rfl
  have sp : gpr c 4 = gpr b 4 := by rw [gc]; rfl
  have q := pb.advance pc sp (by rw [gc]; exact pb.bx)
    (by rw [gc]; rfl) (by rw [gc]; rfl)
  obtain ⟨u,call⟩ := q.here.call q.bank.room 0x27d 0x155e 0xffffed1f
    (pinned1559 p.wide) rfl rfl (by decide)
  have saved := (da.join db).join (.same pc.mem sp)
  obtain ⟨pt,d,_,dist⟩ := q.toPoint.push call
  have entry : Retry.NetworkEntry u 0x27d 1 (pcAt 0x155e) :=
    ⟨⟨pt.mapped,p.wide,pt.ready,pt.rip,pt.bank.free.fewer (by decide),pt.bank.used⟩,
      (access.keep saved.delta.change).keep d.change,by have := pt.high; omega⟩
  have ip : gpr u 7 = stackPtr b := by rw [call.keep 7 (by decide),gc]; exact base
  have orig := d.start.mac (saved.delta.start.mac first len) len
  refine ⟨c,u,(wa.join wb).join lc,saved,q,call,entry,?_,orig.data,?_,?_,?_,?_⟩
  · have change := Binary.store call.mem (Nat.le_trans q.bank.room.low MemoryLayout.limit_le)
    rw [← call.sp] at change
    have block := (Binary.Change.still pc.mem).then change
    rw [show stackPtr c = stackPtr b from sp] at dist
    have dest := layout.move block (by omega) pb.fit
    unfold Destination
    rw [ip]
    refine ⟨⟨mac,orig,len,?_⟩,dest.first,dest.second,dest.last⟩
    intro i lt
    have addr := pb.room.address (i := i) (by omega)
    rw [block.other _ (.inr (by omega))]
    exact bytes i lt
  all_goals rw [ip,← show stackPtr c = stackPtr b from sp]
  · omega
  · exact d.change.read ⟨q.one.low,q.one.mem⟩
  · exact d.change.read ⟨q.two.low,q.two.mem⟩
  · exact d.change.read ⟨q.three.low,q.three.mem⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
