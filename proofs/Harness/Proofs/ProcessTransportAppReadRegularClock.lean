import Harness.Proofs.ProcessTransportAppReadRegularClockSpec
import Harness.Proofs.ProcessScrubWrite
import Harness.Proofs.ProcessScrubClean
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessAppSendLow
import Harness.Proofs.ProcessServiceCallsClockProof

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer X86Proofs
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall protectedCleanThrough certQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

private theorem below {i : Nat} (h : i < 0x4c6e) :
    (pcAt i).toNat < 0x100004c6e := by
  change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 i).toNat < 0x100004c6e
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
  omega

private theorem away {i : Nat} (lo : i < 0x4c6e) (ne : i ≠ 0x90) :
    pcAt i ≠ pcAt 0x90 := by
  intro eq
  have same := congrArg BitVec.toNat eq
  change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 i).toNat = 0x100000090 at same
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat] at same
  omega

private theorem stubPath {r : KernelRun} {k i t : Nat} {s u : Slot.CPU}
    (run : ServiceTrace.Run r k t) (path : CleanProtectedWalk s u)
    (ki : k ≤ i) (it : i ≤ t) (here : Boundary r i s)
    (last : ∀ {j : Nat}, Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      Boundary r m u ∧ CleanLow r i m := by
  rcases protectedCleanThrough ServiceTrace.advanceThrough certQuiet
      run.horizon run.view run.forms path ki it here last with
    ⟨steps,cut⟩ | ⟨m,im,mt,steps,done⟩
  · exact .inl ⟨fun j lo hi => (steps j lo hi).1,cut⟩
  exact .inr ⟨m,im,mt,fun j lo hi => (steps j lo hi).1,done,fun j lo hi => (steps j lo hi).2⟩

theorem regularClock (stub : HighMain.ProtectedStubIn SiteScope.noFill) : RegularClock := by
  intro r k n t i j d s x vs run kn nt here frame push edge room low safe dest
  have limit : (pcAt j).toNat < 0x100100000 := Nat.lt_trans (below low.2.1) (by decide)
  obtain ⟨a,call,ask,reply⟩ := stub frame push room limit safe dest
  have target : ProtectedTarget x := by
    unfold ProtectedTarget
    rw [push.rip]
    exact ⟨by decide,by decide,fun eq => ((by decide : pcAt 0x164 ≠ pcAt 0x18cc) eq).elim⟩
  apply (AppSend.lowStep run kn nt here edge (by rw [frame.rip]; exact below low.1)
    (by rw [frame.rip]; exact away low.1 low.2.2)
    (.stack call.spill (by omega)) target
    (fun _ b => TlsEntrySp.Observation.offset b push.rip)).bind
  rintro l nl lt _ ⟨_,_,_,_,start,entered⟩
  apply (stubPath run ask (by omega) lt start
    (fun b => TlsEntrySp.Observation.offset b call.request.pos.ip)).bind
  rintro p lp pt _ ⟨request,asked⟩
  apply (ServiceTrace.clockAtSite run call room (by omega) pt request).bind
  rintro q pq qt _ ⟨later,b,value,resumed,system,response,sampled⟩
  obtain ⟨u,scopedBack,path⟩ := reply (env := physicalEnv r k t) system response
  have back := CertClockBack.toClockBack (zone := SiteScope.noFill) scopedBack
  apply (stubPath run path (by omega) qt resumed
    (fun dest => TlsEntrySp.Observation.offset dest back.frame.rip low.2.1)).bind
  rintro m qm mt _ ⟨last,returned⟩
  have syscall : CleanLow r p q := by
    intro h ph hq user
    rw [sampled h ph hq user]
    decide
  exact .inr ⟨m,Nat.le_refl _,mt,.empty,by omega,a,b,u,value,last,call,system,response,
    ⟨back,(CleanProtectedWalk.forget path).walk⟩,
    CleanLow.join (CleanLow.join entered asked) (CleanLow.join syscall returned)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
