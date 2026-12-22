import Harness.Proofs.AppWalkReturn
import Harness.Proofs.AppWalkTraceStart
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessTransportAppHandshakeTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k i t : Nat} {z : Socket} {root a s u : Slot.CPU}
    {ok : Bool} {first : Clock.Reading}

theorem TraceConnection.preserve (c : TraceConnection r k z s ok)
    (reach : Reach (config r k) z) (mem : u.external = s.external) :
    TraceConnection r k z u ok := by
  rcases c with ⟨no,down,clean⟩ | ⟨up,on,live,peer,net⟩
  · exact .inl ⟨no,by rw [mem]; exact down,by rw [mem]; exact clean⟩
  have same : SameTransport s u := fun _ _ => by rw [mem]
  exact .inr ⟨by rw [mem]; exact up,by rw [mem]; exact on,live,peer,
    net.preserve reach same (net.access.same mem)⟩

theorem traceRestore (leave : AppHandshake.RegularReturn) (run : ServiceTrace.Run r k t)
    (lo : k ≤ i) (hi : i ≤ t) (boundary : Boundary r i s) (reach : Reach (config r k) z)
    (h : Secure.Setup.Opening (physicalEnv r k t) root a (pcAt 0x1af5) first)
    (delta : Secure.StartDelta a s ((stackPtr a).toNat+24)) (sp : stackPtr s = stackPtr a)
    (exactSP : stackPtr s = 0x103fef930)
    (point : Secure.Point s 0x1604 8 []) (answer : gpr s 3 = if ok then 1 else 0)
    (verified : memLoad s.external Secure.verifiedAddr 8 = if ok then 1 else 0)
    (connection : TraceConnection r k z s ok)
    (history : memLoad s.external Secure.connectedAddr 8 = 1 → ActiveSetup r k i)
    (arena : memLoad s.external Secure.startedAddr 8 = 1 → ArenaBefore r k i)
    (post : memLoad s.external Secure.startedAddr 8 = 1 → PostHistory r k i) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      ∃ y v good, Boundary r l v ∧ Reach (config r k) y ∧ TraceStarted r k y root v good ∧
        (memLoad v.external Secure.connectedAddr 8 = 1 → ActiveSetup r k l) ∧
        (memLoad v.external Secure.startedAddr 8 = 1 → ArenaBefore r k l) ∧
        (memLoad v.external Secure.startedAddr 8 = 1 → PostHistory r k l) := by
  have upper := (restoreFrame h delta sp).2
  apply ServiceTrace.Through.bind (leave run lo hi boundary reach
    (point.reduce (j := 0) (by decide)).toFrame upper exactSP)
  rintro l il le _ ⟨v,last,model,here,kept,out,mem,result,restored,clean⟩
  have total := h.delta.start.join (delta.widen (by have := h.dist; omega))
  refine .inr ⟨l,Nat.le_refl _,le,ServiceTrace.During.empty,z,v,ok,last,model,
    ⟨here,returnedStack h sp out,kept,total.join (Secure.Delta.same mem).start,
      ?_,by rw [mem,verified],connection.preserve model mem⟩,?_,?_,?_⟩
  · rw [result,dword,answer]
    cases ok <;> rfl
  · intro connected
    rw [mem] at connected
    exact ActiveSetup.advance (history connected) il restored
  · intro started
    rw [mem] at started
    exact ArenaBefore.mono (arena started) il
  · intro started
    rw [mem] at started
    exact PostHistory.low (post started) il clean

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
