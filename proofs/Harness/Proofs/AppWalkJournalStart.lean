import Harness.Proofs.AppWalkJournalStartSpec
import Harness.Proofs.AppWalkSecure
import Harness.Proofs.Guarantees.AuthorizeSetup
import Harness.Proofs.ProcessTransportAppEntryJournal
import Harness.Proofs.ProcessTransportAppHandshakeJournal
import Harness.Proofs.ProcessTransportConnectJournalSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet setupReady)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {start k n m t : Nat} {z : Socket} {root a s u : Slot.CPU}
    {ok : Bool} {first : Clock.Reading}

theorem JournalConnection.preserve (c : JournalConnection start r k n t z s ok)
    (link : JournalLinked start r k m t (config r k) z u)
    (mem : u.external = s.external) : JournalConnection start r k m t z u ok := by
  rcases c with ⟨no,down,clean⟩ | ⟨up,on,peer,session⟩
  · exact .inl ⟨no,by rw [mem]; exact down,by rw [mem]; exact clean⟩
  have same : SameTransport s u := fun _ _ => by rw [mem]
  have network := session.network.preserve link.reach same (session.network.access.same mem)
  exact .inr ⟨by rw [mem]; exact up,by rw [mem]; exact on,peer,link,session.online,network⟩

theorem journalRestore (leave : AppHandshake.JournalReturn) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (link : JournalLinked start r k n t (config r k) z s)
    (h : Secure.Setup.Opening (physicalEnv r k t) root a (pcAt 0x1af5) first)
    (delta : Secure.StartDelta a s ((stackPtr a).toNat+24)) (sp : stackPtr s = stackPtr a)
    (point : Secure.Point s 0x1604 8 []) (answer : gpr s 3 = if ok then 1 else 0)
    (verified : memLoad s.external Secure.verifiedAddr 8 = if ok then 1 else 0)
    (connection : JournalConnection start r k n t z s ok) :
    (JournalQuiet r start t ∧ PostCallsExit r start t) ∨ ∃ m u,
      n < m ∧ JournalLinked start r k m t (config r k) z u ∧
        JournalStarted start r k m t z root u ok := by
  obtain ⟨low,upper⟩ := restoreFrame h delta sp
  rcases leave p view forms link (point.reduce (j := 0) (by decide)).toFrame low upper with
    ⟨quiet,calls⟩ | ⟨m,u,lt,last,here,kept,out,mem,result⟩
  · exact .inl ⟨quiet,.ofLive calls⟩
  have total := h.delta.start.join (delta.widen (by have := h.dist; omega))
  refine .inr ⟨m,u,lt,last,here,returnedStack h sp out,kept,
    total.join (Secure.Delta.same mem).start,?_,by rw [mem,verified],
    connection.preserve last mem⟩
  rw [result,dword,answer]
  cases ok <;> rfl

theorem secureStartJournal (entry : AppEntry.StartJournal) (configure : ConfigureNetworkJournal)
    (handshake : AppHandshake.JournalWalk) (leave : AppHandshake.JournalReturn) : SecureStartJournal := by
  intro r ed start k n t z s pin p view library forms dispatch sends keyed link
    socket idle scrub addr point arg access write low
  rcases entry pin p view forms dispatch library keyed link socket idle point arg access
      write low with done | ⟨i,b,lt,mid,⟨a,first,h,delta,sp,same,room,vf,cn,branch⟩,before⟩
  · exact .inl done
  have verified := vf.trans (clearedByte (s := s) scrub.1)
  have connected := cn.trans (clearedByte (s := s) scrub.2.1)
  rcases branch with ⟨early,clean⟩ | ⟨setup,started⟩
  · have offline : JournalConnection start r k i t z b false :=
      .inl ⟨rfl,connected,clean.imp_right (fun untouched => untouched.2 scrub.2.2.2)⟩
    rcases journalRestore (ok := false) leave p view forms mid h delta sp early.toPoint
        early.bx verified offline with done | ⟨m,u,later,back,result⟩
    · exact .inl done
    exact .inr ⟨m,z,u,false,Nat.lt_trans lt later,back,result,by simp⟩
  have total := h.delta.start.join (delta.widen (by have := h.dist; omega))
  have macAt := callerAddress access addr total
  have state := socket.preserve link.reach.tracked.valid.1 same
  rcases configure (nic := (config r k).nicMac) mid p view forms sends setup room
      macAt state idle with ⟨quiet,calls⟩ | ⟨j,c,y,lt2,next,saved,ready,_,empty,status,network⟩
  · exact .inl ⟨quiet,.ofLive calls⟩
  rcases handshake pin p view library keyed forms dispatch next ready empty status with
    done | ⟨l,w,d,ok,lt3,last,completed,checks,live⟩
  · exact .inl done
  obtain ⟨change,stack,flag,on,down⟩ :=
    afterHandshake delta sp verified connected started saved completed
  have connection : JournalConnection start r k l t w d ok := by
    rcases live with ⟨_,no,_,unchanged⟩ | ⟨up,session⟩
    · exact .inl ⟨no,down unchanged,.inl on⟩
    · exact .inr ⟨completed.marked up,on,session⟩
  rcases journalRestore (ok := ok) leave p view forms last h change stack completed.point
      completed.answer flag connection with done | ⟨m,u,later,back,result⟩
  · exact .inl done
  refine .inr ⟨m,w,u,ok,by omega,back,result,?_⟩
  intro yes
  have up : gpr c 0 = 0 := by
    rcases live with ⟨_,no,_⟩ | ⟨up,_⟩
    · simp [yes] at no
    · exact up
  exact setupReady (before setup.rip) (network up) (checks yes)
    (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
