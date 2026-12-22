import Harness.Proofs.AppWalkReturn
import Harness.Proofs.ProcessTransportAppEntrySpec
import Harness.Proofs.ProcessTransportConnectConfigure
import Harness.Proofs.ProcessTransportConnectResolve
import Harness.Proofs.ProcessTransportPollCalls
import Harness.Proofs.ProcessTransportPollTailSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Network.Fixture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem afterHandshake {r : KernelRun} {k n m : Nat} {a b c d : Slot.CPU} {ok : Bool}
    (d1 : Secure.StartDelta a b ((stackPtr a).toNat+24))
    (sp : stackPtr b = stackPtr a)
    (verified : memLoad b.external Secure.verifiedAddr 8 = 0)
    (connected : memLoad b.external Secure.connectedAddr 8 = 0)
    (started : memLoad b.external Secure.startedAddr 8 = 1)
    (saved : Secure.Setup.Saved b c) (done : AppHandshake.Completed r k n m c d ok) :
    Secure.StartDelta a d ((stackPtr a).toNat+24) ∧ stackPtr d = stackPtr a ∧
    memLoad d.external Secure.verifiedAddr 8 = (if ok then 1 else 0) ∧
    memLoad d.external Secure.startedAddr 8 = 1 ∧
    (d.external = c.external → memLoad d.external Secure.connectedAddr 8 = 0) := by
  have d2 := saved.delta.start
  have d3 := done.delta.start
  rw [sp] at d2
  rw [saved.sp,sp] at d3
  refine ⟨(d1.join d2).join d3,done.sp.trans (saved.sp.trans sp),?_,
    done.started.trans ((saved.flags.byte (a := Secure.startedAddr) (.inr (.inr rfl))).trans started),?_⟩
  · rw [done.verified,saved.flags.byte (a := Secure.verifiedAddr) (.inl rfl),verified]
  intro unchanged
  rw [unchanged]
  exact (saved.flags.byte (a := Secure.connectedAddr) (.inr (.inl rfl))).trans connected

theorem secureStart (entry : AppEntry.Start) (tail : Poll.TailReplay)
    (handshake : AppHandshake.Walk) (leave : AppHandshake.Return) : SecureStart := by
  intro r ed k n t z s pin p view library forms dispatch sends keyed link
    socket idle scrub addr point arg access write low
  rcases entry pin p view forms dispatch library keyed link socket idle point arg access
      write low with done | ⟨i,b,lt,mid,a,first,h,delta,sp,same,room,vf,cn,branch⟩
  · exact .inl done
  have verified := vf.trans (clearedByte (s := s) scrub.1)
  have connected := cn.trans (clearedByte (s := s) scrub.2.1)
  rcases branch with ⟨early,clean⟩ | ⟨start,started⟩
  · have offline : Connection r k i t z b false :=
      .inl ⟨rfl,connected,clean.imp_right (fun untouched => untouched.2 scrub.2.2.2)⟩
    rcases restore (ok := false) leave p view forms mid h delta sp early.toPoint early.bx verified offline with
      done | ⟨m,u,later,back,result⟩
    · exact .inl done
    exact .inr ⟨m,z,u,false,Nat.lt_trans lt later,back,result⟩
  have total := h.delta.start.join (delta.widen (by have := h.dist; omega))
  have macAt := callerAddress access addr total
  have state := socket.preserve link.reach.tracked.valid.1 same
  have run : Simulates r k t := fun {_ _} edge => p.simulates view forms edge
  obtain ⟨opening,online⟩ := Poll.callsOfTail (cfg := config r k) p run view dispatch sends
    (tail p run view dispatch sends)
  have net := Linked.configurePath (nic := (config r k).nicMac) mid p view forms sends
    start room macAt state idle
  rcases net.resolve opening online with done | ⟨j,c,y,lt2,next,saved,ready,_,empty,status⟩
  · exact .inl done
  rcases handshake pin p view library keyed forms dispatch sends next ready empty status with
    done | ⟨l,w,d,ok,lt3,last,completed,live⟩
  · exact .inl done
  obtain ⟨change,stack,flag,on,down⟩ :=
    afterHandshake delta sp verified connected started saved completed
  have connection : Connection r k l t w d ok := by
    rcases live with ⟨_,no,_,unchanged⟩ | ⟨up,session,eligible,can⟩
    · exact .inl ⟨no,down unchanged,.inl on⟩
    · exact .inr ⟨completed.marked up,on,session,eligible,can⟩
  rcases restore (ok := ok) leave p view forms last h change stack completed.point completed.answer flag
      connection with done | ⟨m,u,later,back,result⟩
  · exact .inl done
  exact .inr ⟨m,w,u,ok,by omega,back,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
