import Harness.Proofs.Transport.ReceiveRoutineJournalSpec
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportCursorJournalClock
import Harness.Proofs.ProcessTransportRecvJournalSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem journal (recv : Recv.JournalReceive) : Journal := by
  intro start r k n t cfg s entry z p cut view forms link online net args here target
  have sim : Simulates r k t := cut.simulates view forms
  obtain ⟨limit,safe,w,x,a,sample⟩ := fromLibrary args here (link.backed view)
  have atStub : JournalTarget a.RIP := by rw [sample.call.request.pos.ip]; decide
  rcases link.walkQuiet cut sim sample.before atStub with done | ⟨j,nj,atClock,qj⟩
  · exact .inl done
  rcases atClock.clockQuiet cut view (cut.dispatches view) sample.call with done |
      ⟨l,b,value,jl,back,edge,reply,ql⟩
  · exact .inl done
  obtain ⟨u,_,path,d,branch⟩ :=
    sample.dispatch (env := physicalEnv r k t) net.access limit safe edge reply
  have dest : JournalTarget u.RIP := by
    rcases branch with ⟨_,ip,_⟩ | ⟨v,call⟩
    · rw [ip]
      exact target
    · rw [call.point.rip]
      decide
  rcases back.walkQuiet cut sim path dest with done | ⟨m,lm,atBranch,qm⟩
  · exact .inl done
  have floorU : floor ≤ (stackPtr s).toNat - 72 := by
    have dist := sample.savedArgs.dist
    have room := sample.call.room
    omega
  have nu := net.above link.reach d (Nat.le_trans (by decide) floorU)
  have same := SameTransport.above d (Nat.le_trans (by decide) floorU)
  have dead : Dead s → Dead u :=
    fun old => (same.load Global.state 32 (by decide)).trans old
  have spill : Recv.CallbackOutput s s u := Recv.Writes.stack d (by omega) (Nat.le_refl _)
  have quiet := qj.join (ql.join qm)
  rcases branch with ⟨ready,ip,sp,kept,_⟩ | ⟨v,call⟩
  · exact .inr ⟨m,u,z,by omega,atBranch,quiet,ready,ip,sp,kept,.refl _,online,⟨p,nu⟩,dead,spill⟩
  have input := call.input args here.ip d
  rcases recv input cut view forms atBranch online nu with done |
      ⟨i,y,z',mi,atRet,ret,dead',qi,writes⟩
  · exact .inl done
  obtain ⟨f,result⟩ := call.returned limit safe ret.frame ret.sp ret.saved
  have last : JournalTarget f.RIP := by rw [result.rip]; exact target
  rcases atRet.walkQuiet cut sim result.path last with done | ⟨o,io,final,qo⟩
  · exact .inl done
  obtain ⟨q,ny⟩ := ret.access
  have further : Recv.CallbackOutput s u y :=
    Recv.Writes.callback writes call.depth call.dst call.cap
  refine .inr ⟨o,f,z',by omega,final,quiet.join (qi.join qo),
    result.ready,result.rip,result.stack,result.kept,ret.same,ret.online,
    ⟨q,ny.same atRet.reach result.mem⟩,?_,spill.join (further.join (.same result.mem))⟩
  intro old
  unfold Dead
  rw [result.mem]
  exact dead' (dead old)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
