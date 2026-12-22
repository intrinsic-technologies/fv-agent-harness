import Harness.Proofs.ProcessTransportConnectBegin
import Harness.Proofs.ProcessTransportConnectJournalRandom

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {start : Nat}

section
variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s a b x u root : Slot.CPU} {i j d : Nat} {vs : List Word} {prior : Seed}

theorem JournalLinked.readTime (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (f : Fr s i d vs) (call : CertClockCall s x a j)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (allow : JournalTarget (pcAt j) := by decide) :
    JournalCut r start t ∨ ∃ m b u value, n < m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ CertClockBack (physicalEnv r k t) s a b u j d vs value := by
  rcases h.walkQuiet p run call.cert (by rw [call.request.pos.ip]; decide) with done|⟨o,lo,asked,pre⟩
  · exact .inl done
  rcases asked.clockQuiet p view dispatch call with done|⟨l,b,v,lt,reply,edge,resp,mid⟩
  · exact .inl done
  obtain ⟨u,back⟩ := call.resume f edge resp target safe
  rcases reply.walkQuiet p run back.cert (by rw [back.frame.rip]; exact allow) with done|⟨m,le,link,post⟩
  · exact .inl done
  exact .inr ⟨m,b,u,v,by omega,link,pre.join (mid.join post),back⟩

theorem JournalLinked.beginConnect (h : JournalLinked start r k n t cfg (netConnect z prior) s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (f : Fr s 0x2a3 41 [pcAt 0x1568])
    (room : globalEnd + 328 ≤ (stackPtr s).toNat) (idle : z.phase = .idle)
    (data : ConnectionData s cfg z) :
    JournalCut r start t ∨ ∃ m u seed, n < m ∧ JournalLinked start r k m t cfg (netConnect z seed) u ∧
      NoSend r (k+n) (k+m) ∧
      ((DirectBack s u 0x1568 ∧ gpr u 0 = 0xffffffff) ∨
       (∃ pad, Fr u 0x352 36 (connectSaved s pad []) ∧
        ConnectContext s u ∧ (stackPtr u).toNat+40 = (stackPtr s).toNat ∧
        ConnectWait u cfg (netConnect z seed) ∧ gpr u 3 = gpr s 7 ∧ gpr u 14 = 0)) := by
  obtain ⟨a,req⟩ := randomRequest (n := 36) f
  rcases h.walkQuiet p run req.path (by rw [req.frame.rip]; decide) with done|⟨o,lo,asked,pre⟩
  · exact .inl done
  rcases asked.randomQuiet p view dispatch req with done|⟨l,b,v,lt,reply,rnd,mid⟩
  · exact .inl done
  by_cases full : gpr b 0 = 6
  · obtain ⟨u,seed,pad,walk,init,wait,_,frame,_,timeout,resend⟩ :=
      rnd.opening full data.access data.route data.socket idle data.reach
    obtain ⟨ctx,depth⟩ := ConnectContext.initial rnd init room
    rcases reply.walkQuiet p run walk (by rw [frame.rip]; decide) with done|⟨m,le,last,post⟩
    · exact .inl done
    exact .inr ⟨m,u,seed,by omega,last.model wait.reach,pre.join (mid.join post),
      .inr ⟨pad,frame,ctx,depth,wait,timeout,resend⟩⟩
  · obtain ⟨u,walk,ready,ip,sp,kp,fail,_,_,writes,_⟩ :=
      rnd.reject full data.access idle data.reach
    rcases reply.walkQuiet p run walk (by rw [ip]; decide) with done|⟨m,le,last,post⟩
    · exact .inl done
    exact .inr ⟨m,u,prior,by omega,last,pre.join (mid.join post),
      .inl ⟨⟨ready,ip,sp,kp,writes (by omega)⟩,fail⟩⟩

theorem JournalLinked.startDeadline (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (f : Fr s 0x352 36 vs) (ctx : ConnectContext root s)
    (depth : (stackPtr s).toNat+40 = (stackPtr root).toNat)
    (room : globalEnd+328 ≤ (stackPtr root).toNat) (wait : ConnectWait s cfg z) :
    JournalCut r start t ∨ ∃ m u, n < m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ Fr u 0x36c 36 vs ∧ ConnectContext root u ∧
      (stackPtr u).toNat+40 = (stackPtr root).toNat ∧ ConnectWait u cfg z := by
  obtain ⟨x,a,call⟩ := startConnectClock (n := 30) f
  rcases h.readTime p run view dispatch f call with done|⟨l,b,v,value,lt,link,pre,back⟩
  · exact .inl done
  obtain ⟨after,dist⟩ := ctx.clock depth room back
  obtain ⟨u,path,frame,next,_,_,sp,keep⟩ := (wait.clock call back).timer back.frame
  rcases link.walkQuiet p run path.walk (by rw [frame.rip]; decide) with done|⟨m,le,last,post⟩
  · exact .inl done
  exact .inr ⟨m,u,by omega,last,pre.join post,frame,
    after.same path.mem sp (keep 12 (by decide)) (keep 13 (by decide)),by rw [sp,dist],next⟩

end

end JobChannel.HTTPS.Agent.ServiceElf.Transport
