import Harness.Proofs.ServiceStringPostHistory
import Harness.Proofs.ProcessTransportAppFinishTraceCall
import Harness.Proofs.ProcessTransportAppFinishRun
import Harness.Proofs.ProcessTransportAppReadRegularClockSpec
import Harness.Proofs.Guarantees.TlsJournalTraceSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k root n t : Nat} {z : Socket}
    {s u : Slot.CPU} {vs : List Word}

theorem Visit.progressHistory (run : ServiceTrace.Run r k t)
    (start : Visit r k root t n z s) (h : PostHistory r k n) (path : Segment s u) (diff : s.RIP ≠ u.RIP) :
    Stopped r k root t ∨ ∃ m, n < m ∧ Visit r k root t m z u ∧ PostHistory r k m ∧ CleanLow r n m := by
  rcases path.progress run start diff with cut | ⟨m,lt,last,low⟩
  · exact .inl cut
  exact .inr ⟨m,lt,last,h.low (Nat.le_of_lt lt) low,low⟩

theorem Active.alertHistory (live : Active r k root t n z s)
    (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)
    (online : TlsTraceOnline) (prior : PostHistory r k n)
    (here : Point s 0x1857 6 vs) (addr : (stackPtr s).toNat = 0x103fef960)
    (bank : FinishBank vs) (arena : ArenaBefore r k root) :
    Stopped r k root t ∨ ∃ m y w, n < m ∧ Visit r k root t m y w ∧ PostHistory r k m ∧
      Point w 0x1863 6 vs ∧ Saved s w ∧ CloseWait w (AppWalk.config r k) y := by
  obtain ⟨u,v,entry⟩ := AppFinish.notify here
  rcases entry.traceEntry run key arena live.visit addr (alertBank entry bank)
      (fun _ => prior) with cut | ⟨j,lj,low,ip,mid,inside,outer⟩
  · exact .inl cut
  have hist := prior.low lj low
  obtain ⟨peer,net⟩ := live.peer
  have after := net.preserve mid.reach entry.preserve (.backed (mid.backed run.view))
  have setup := live.setup.advance lj (NoReset.low low)
  have result := online run mid.hi mid.here mid.reach inside outer live.online after
    (entry.point.push entry.push).1.mapped setup
  rcases mid.toPrefix.follow result with cut |
      ⟨m,_,pre,y,q,w,lt,last,reach,phase,network,_,res,pending,back,region⟩
  · exact .inl cut
  have clear : (slotCpu r j).RIP ≠ pcAt 0x90 := by rw [ip]; decide
  have hm := hist.call (f := .mbedtls_ssl_close_notify) lt (by decide) inside outer
    pending back (serviceUser_iff.mpr last.user) region clear
  obtain ⟨pw,saved,_⟩ := entry.resume res (by decide)
  exact .inr ⟨m,y,w,by omega,⟨pre,last,reach⟩,hm,pw,saved,
    waitOfNetwork reach phase network⟩

theorem Active.timedHistory (live : Active r k root t n z s)
    (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)
    (online : TlsTraceOnline) (prior : PostHistory r k n)
    (p : Point s 0x1840 6 vs) (addr : (stackPtr s).toNat = 0x103fef960)
    (bank : FinishBank vs) (arena : ArenaBefore r k root) :
    Stopped r k root t ∨ ∃ m y w, n < m ∧ Visit r k root t m y w ∧ PostHistory r k m ∧
      Point w 0x1863 6 vs ∧ Saved s w ∧ CloseWait w (AppWalk.config r k) y := by
  obtain ⟨b,h,g,mem,whereAt⟩ := timed p
  have save := Saved.read g mem
  rcases whereAt with pb | pb
  · rcases Visit.progressHistory run live.visit prior h.path (by rw [p.rip,pb.rip]; decide)
      with cut | ⟨m,lt,last,hist,_⟩
    · exact .inl cut
    obtain ⟨peer,net⟩ := live.peer
    exact .inr ⟨m,z,b,lt,last,hist,pb,save,(waitOfNetwork live.visit.reach live.online net).same mem⟩
  rcases Visit.progressHistory run live.visit prior h.path (by rw [p.rip,pb.rip]; decide)
      with cut | ⟨i,lt,next,hist,low⟩
  · exact .inl cut
  have active := live.preserve run.view next (sameMemory mem) (Nat.le_of_lt lt) low
  rcases active.alertHistory run key online hist pb (by rw [save.sp,addr]) bank arena with
    cut | ⟨m,y,w,later,last,history,pw,saved,wait⟩
  · exact .inl cut
  exact .inr ⟨m,y,w,Nat.lt_trans lt later,last,history,pw,save.join saved,wait⟩

theorem Visit.notifyHistory (start : Visit r k root t n z s)
    (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)
    (online : TlsTraceOnline) (clock : AppRead.RegularClock) (prior : PostHistory r k n)
    (p : Point s 0x1832 6 vs)
    (verified : memLoad s.external verifiedAddr 8 = 1 → memLoad s.external connectedAddr 8 = 1)
    (active : memLoad s.external connectedAddr 8 = 1 → Active r k root t n z s)
    (addr : (stackPtr s).toNat = 0x103fef960) (bank : FinishBank vs)
    (arena : ArenaBefore r k root) :
    Stopped r k root t ∨ ∃ m y w, n < m ∧ Visit r k root t m y w ∧ PostHistory r k m ∧
      Point w 0x1863 6 vs ∧ Saved s w ∧
      (memLoad w.external connectedAddr 8 = 1 → CloseWait w (AppWalk.config r k) y) := by
  obtain ⟨b,pb,h,g,mem⟩ := AppFinish.verifiedTest p
  have save := Saved.read g mem
  split at pb
  · rcases Visit.progressHistory run start prior h.path (by rw [p.rip,pb.rip]; decide)
      with cut | ⟨m,lt,last,hist,_⟩
    · exact .inl cut
    refine .inr ⟨m,z,b,lt,last,hist,pb,save,fun conn => ?_⟩
    rw [mem] at conn
    obtain ⟨peer,net⟩ := (active conn).peer
    exact (waitOfNetwork start.reach (active conn).online net).same mem
  rename_i yes
  have one : memLoad s.external verifiedAddr 8 = 1 := by simpa using yes
  rcases Visit.progressHistory run start prior h.path (by rw [p.rip,pb.rip]; decide)
      with cut | ⟨i,li,mid,hist,low⟩
  · exact .inl cut
  have live := (active (verified one)).preserve run.view mid (sameMemory mem) (Nat.le_of_lt li) low
  obtain ⟨x,call,edge⟩ := requestClock pb
  have ask := clock (d := 0) (j := 0x1840) run mid.lo mid.hi mid.here pb.toFrame
    call edge (by rw [save.sp,addr]; decide) (by decide) (by decide) (by decide)
  rcases mid.toPrefix.follow ask with cut | ⟨j,le,pre,lt,a,w,c,value,last,_,_,_,ans,gap⟩
  · exact .inl cut
  obtain ⟨pc,sc,same⟩ := resumeClock (r := r) (k := k) (t := t) pb ans
  have next : Visit r k root t j z c := ⟨pre,last,mid.reach⟩
  have updated := live.preserve run.view next same le gap
  rcases updated.timedHistory run key online (hist.low le gap) pc (by rw [sc.sp,save.sp,addr])
      bank arena with cut | ⟨m,y,u,lm,done,post,pu,su,wait⟩
  · exact .inl cut
  exact .inr ⟨m,y,u,by omega,done,post,pu,save.join (sc.join su),fun _ => wait⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
