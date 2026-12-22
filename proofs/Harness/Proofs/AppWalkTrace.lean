import Harness.Proofs.AppWalkTraceReturn
import Harness.Proofs.AppWalkSecure
import Harness.Proofs.ProcessTransportAppEntryTrace
import Harness.Proofs.ProcessTransportConnectThroughSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem traceStart (entry : AppEntry.StartThroughHistory) (configure : ConfigureThrough)
    (handshake : AppHandshake.RegularWalk) (leave : AppHandshake.RegularReturn) :
    TraceStart := by
  intro r k i t z s run lo hi atI reach keyed socket idle scrub addr point arg access write _ exactSP base
  apply ServiceTrace.Through.bind (entry run lo hi atI reach keyed point arg
    access write exactSP)
  rintro j ij jt _ ⟨b,atJ,model,⟨a,first,h,delta,sp,same,_,vf,cn,branch⟩,pos,history,arena,post⟩
  have kj := Nat.le_trans lo ij
  have verified := vf.trans (clearedByte (s := s) scrub.1)
  have connected := cn.trans (clearedByte (s := s) scrub.2.1)
  have initially : memLoad s.external Secure.startedAddr 8 ≠ 1 := by
    rw [clearedByte (s := s) scrub.2.2.1]
    decide
  rcases branch with ⟨early,clean⟩ | ⟨start,started⟩
  · have offline : TraceConnection r k z b false :=
      .inl ⟨rfl,connected,clean.imp_right (fun untouched => untouched.2 scrub.2.2.2)⟩
    refine traceRestore (ok := false) leave run kj jt atJ model h delta sp pos
      early.toPoint early.bx verified offline ?_ (arena initially) (post initially)
    intro one
    exact False.elim ((by decide : (0 : BitVec 8) ≠ 1) (connected.symm.trans one))
  have setup : ActiveSetup r k j := history start.rip
  have total := h.delta.start.join (delta.widen (by have := h.dist; omega))
  have macAt := callerAddress access addr total
  have state := socket.preserve reach.tracked.valid.1 same
  apply ServiceTrace.Through.bind (configure run kj jt atJ model start macAt state idle pos)
  rintro l jl lt _ ⟨y,c,atL,online,saved,ready,posC,_,empty,status,configured,clean⟩
  have kl := Nat.le_trans kj jl
  have beforeHandshake : ActiveSetup r k l :=
    ActiveSetup.advance setup jl configured
  have postAtHandshake : PostHistory r k l :=
    PostHistory.low (post initially started) jl clean
  have netDelta := saved.delta.start
  rw [sp] at netDelta
  have posA := saved.sp.trans sp
  have upper := (restoreFrame h (delta.join netDelta) posA).2
  have frame : stackPtr c + 80 = Http.Cpu.stackBuf s := by
    rw [←base,posA,←h.stack]
    simp only [BitVec.add_assoc] <;> rfl
  have unverified : memLoad c.external Secure.verifiedAddr 8 ≠ 1 := by
    rw [saved.flags.byte (a := Secure.verifiedAddr) (.inl rfl),verified]
    decide
  apply ServiceTrace.Through.bind (handshake run kl lt atL online keyed ready empty status
    posC upper frame base unverified beforeHandshake postAtHandshake)
  rintro m lm mt _ ⟨w,d,ok,atM,last,completed,live,handshakeSpan,postAtReturn⟩
  obtain ⟨change,stack,flag,on,down⟩ :=
    afterHandshake delta sp verified connected started saved completed
  have connection : TraceConnection r k w d ok := by
    rcases live with ⟨_,no,_,unchanged⟩ | ⟨up,phase,peer⟩
    · exact .inl ⟨no,down unchanged,.inl on⟩
    · exact .inr ⟨completed.marked up,on,phase,peer⟩
  exact traceRestore (ok := ok) leave run (Nat.le_trans kl lm) mt atM last h change stack
    (completed.sp.trans posC) completed.point completed.answer flag connection
    (fun _ => ActiveSetup.advance beforeHandshake lm handshakeSpan)
    (fun _ => ArenaBefore.mono (arena initially started) (Nat.le_trans jl lm))
    (fun _ => postAtReturn)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
