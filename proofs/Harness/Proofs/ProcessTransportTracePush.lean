import Harness.Proofs.ProcessTransportTraceIdle
import Harness.Proofs.ProcessTransportProtectedPushCycle
import Harness.Proofs.ProcessTransportProtectedPushClock
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessServiceCallsClockDepth

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open _root_.Harness.Proofs.Headline.Transport (Socket Reach Peer)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

namespace SendTrace
variable {r : KernelRun} {k i t d j : Nat} {root s u : Slot.CPU}
    {cfg : FilterConfig} {old z : Socket} {params : Peer} {vs : List CoreTransfer.Word}

local notation "advance" => _root_.Harness.Proofs.Headline.Transport.push

private theorem headPc (h : Push.Head root s cfg old z params d vs) :
    s.RIP ≠ pcAt 0x1a82 ∧ s.RIP.toNat < 0x100004c6e := by
  rcases h.branch with exit | ⟨next,_⟩
  · rw [exit.frame.rip]; decide
  · rw [next.frame.rip]; decide

theorem clockSite {x y a : Slot.CPU} {ra top : Nat}
    (run : ServiceTrace.Run r k t)
    (req : CertClockCall (zone := SiteScope.noFill) x y a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr x).toNat)
    (upper : (stackPtr x).toNat ≤ top)
    (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i a) :
    Runs r k i t top fun l =>
      i < l ∧ ∃ b value, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Clock.Response a b value := by
  rcases ServiceTrace.helperClockStackDepth (zone := SiteScope.noFill) run req room ki it before with
    cut | ⟨l,il,lt,steps,later,b,v,back,sys,response,sources,bound,above⟩
  · exact .inl cut
  have clean : CleanLow r i l := by
    intro m im ml user
    rw [sources m im ml user]
    decide
  exact .inr ⟨l,il,lt,⟨steps,clean,Sources.raise bound upper,above.mono upper⟩,later,b,v,back,sys,response⟩

private theorem advanceThrough (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (run : ServiceTrace.Run r k t) (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (h : Push.Published root s cfg old z params 0xd79 d vs)
    (room : Launch.Machine.srcEnd + 200 ≤ (stackPtr root).toNat) :
    Runs r k i t (stackPtr root).toNat fun l =>
      ∃ u, Boundary r l u ∧ Push.Head root u cfg old (advance cfg z params) params d vs := by
  have first : s.RIP ≠ pcAt 0x1a82 := by rw [h.frame.frame.rip]; decide
  have high : 0x100060130 ≤ (stackPtr root).toNat :=
    Nat.le_trans (by decide : 0x100060130 ≤ Launch.Machine.srcEnd) (by omega)
  rcases timer (physicalEnv r k t) h room with ⟨a,path,atA,regs⟩ |
      ⟨x,y,a,call,path,space,upper,back⟩
  · obtain ⟨u,rest,result⟩ := nextHead atA regs
    rcases follow advanceSteps quiet run ki it before (path.join (rest.bound high (by have := atA.frame.sp; omega))) first (headPc result).2 with
        cut | ⟨l,lo,hi,steps,last⟩
    · exact .inl cut
    exact .inr ⟨l,lo,hi,steps,u,last,result⟩
  refine Runs.bind
    (follow advanceSteps quiet run ki it before path first (by rw [call.request.pos.ip]; decide)) ?_
  intro l il lt _ atCall
  refine Runs.bind (clockSite run call space upper (Nat.le_trans ki il) lt atCall) ?_
  rintro m lm mt _ ⟨_,b,value,atReply,sys,reply⟩
  obtain ⟨w,after,atW,regs⟩ := back b value sys reply
  obtain ⟨u,rest,result⟩ := nextHead atW regs
  rcases follow advanceSteps quiet run (by omega) mt atReply (after.join (rest.bound high (by have := atW.frame.sp; omega)))
      (by rw [reply.ip]; decide) (headPc result).2 with cut | ⟨e,me,et,steps,last⟩
  · exact .inl cut
  exact .inr ⟨e,me,et,steps,u,last,result⟩

private theorem sendThrough (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (send : TraceSendSegmentDepth) (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s) (reach : Reach cfg z)
    (h : Push.Sending root s cfg old z params d (pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100004c6e) (safe : SafeReturn (pcAt j))
    (target : ProtectedOffset j) (room : Launch.Machine.srcEnd + 200 ≤ (stackPtr root).toNat) :
    Runs r k i t (stackPtr root).toNat fun l =>
      i < l ∧ ∃ u, Boundary r l u ∧
        (Push.Online root u j vs cfg old z ∨
          (Reach cfg (advance cfg z params) ∧
            Push.Head root u cfg old (advance cfg z params) params d (pcAt j :: vs))) := by
  obtain ⟨a,call,access,route,_,_,args,fields,seg⟩ :=
    pushCall h.frame h.ctx.access h.ctx.route h.ctx.socket h.ctx.peer reach h.ctx.online
      h.regs h.positive
  have depth := h.frame.sp
  have sp := call.sp
  have plain : CleanProtectedWalk s a := by
    refine CleanProtectedWalk.one call.cert (.stack call.delta (by omega)) ?_
      (by rw [h.frame.frame.rip]; decide)
    unfold ProtectedTarget
    rw [call.frame.rip]
    exact ⟨by decide,by decide,fun eq => ((by decide : pcAt 0x3f4 ≠ pcAt 0x18cc) eq).elim⟩
  have path : Track (stackPtr root).toNat s a :=
    ⟨plain,.change call.cert.next call.delta (by omega),.one call.cert.next (by omega)⟩
  refine Runs.bind (follow advanceSteps quiet run ki it before path
    (by rw [h.frame.frame.rip]; decide) (by rw [call.frame.rip]; decide)) ?_
  intro l il lt _ atCall
  have sent : Runs r k l t (stackPtr root).toNat fun m => l < m ∧ ∃ b, ∃ ok : Bool, Boundary r m b ∧
      Reach cfg (if ok then advance cfg z params else z) ∧ SendResult a b 0xd75
        (pushSlots root (pcAt j :: vs)) cfg ok := by
    rcases send (d := d) run (Nat.le_trans ki il) lt atCall reach call.frame access route
        fields args seg (by decide) (by decide) (by decide) (by omega) with
      cut | ⟨m,lm,mt,steps,strict,b,ok,atReply,next,ans,clean,bound,above⟩
    · exact .inl cut
    exact .inr ⟨m,lm,mt,⟨steps,clean,Sources.raise bound (by omega),above.mono (by omega)⟩,strict,b,ok,atReply,next,ans⟩
  refine Runs.bind sent ?_
  rintro m lm mt _ ⟨strict,b,ok,atReply,next,ans⟩
  have first : b.RIP ≠ pcAt 0x1a82 := by rw [ans.frame.rip]; decide
  cases ok with
  | false =>
    obtain ⟨u,rest,result⟩ := failure h call reach ans (Nat.lt_trans limit (by decide)) safe target
    rcases follow advanceSteps quiet run (by omega) mt atReply
      rest first (by rw [result.frame.rip]; exact limit)
        with cut | ⟨e,me,et,steps,last⟩
    · exact .inl cut
    exact .inr ⟨e,me,et,steps,by omega,u,last,.inl result⟩
  | true =>
    obtain ⟨w,rest,qw⟩ := success h call reach ans
    refine Runs.bind (follow advanceSteps quiet run (by omega) mt atReply
      rest first
      (by rw [qw.frame.frame.rip]; decide)) ?_
    intro e me et _ atTimer
    rcases advanceThrough advanceSteps quiet run (by omega) et atTimer qw room with cut |
        ⟨f,ef,ft,steps,u,last,result⟩
    · exact .inl cut
    exact .inr ⟨f,ef,ft,steps,by omega,u,last,.inr ⟨next,result⟩⟩

private theorem pushLoop (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (send : TraceSendSegmentDepth) (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s) (reach : Reach cfg z)
    (h : Push.Head root s cfg old z params d (pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100004c6e) (safe : SafeReturn (pcAt j))
    (target : ProtectedOffset j) (room : Launch.Machine.srcEnd + 200 ≤ (stackPtr root).toNat) :
    Runs r k i t (stackPtr root).toNat fun l =>
      ∃ u z', Boundary r l u ∧ Push.Online root u j vs cfg old z' := by
  suffices go : ∀ fuel m, k ≤ m → m ≤ t → t < m + fuel → ∀ (x : Slot.CPU) (cur : Socket),
      Boundary r m x → Reach cfg cur → Push.Head root x cfg old cur params d (pcAt j :: vs) →
      Runs r k m t (stackPtr root).toNat fun l =>
        ∃ u z', Boundary r l u ∧ Push.Online root u j vs cfg old z' from
    go (t+1) i ki it (by omega) s z before reach h
  intro fuel
  induction fuel with
  | zero => intro m _ _ bound; omega
  | succ fuel ih =>
    intro m km mt bound x cur atX reachable head
    have first := (headPc head).1
    rcases choose head reachable (Nat.lt_trans limit (by decide)) safe target with
        ⟨u,path,answer⟩ | ⟨u,path,ready⟩
    · rcases follow advanceSteps quiet run km mt atX path first (by rw [answer.frame.rip]; exact limit) with
          cut | ⟨l,ml,lt,steps,last⟩
      · exact .inl cut
      exact .inr ⟨l,ml,lt,steps,u,cur,last,answer⟩
    refine Runs.bind (follow advanceSteps quiet run km mt atX path first
      (by rw [ready.frame.frame.rip]; decide)) ?_
    intro a ma at' _ atSend
    refine Runs.bind (sendThrough advanceSteps quiet send run (by omega) at' atSend
      reachable ready limit safe target room) ?_
    rintro b ab bt _ ⟨strict,y,atY,result | ⟨next,again⟩⟩
    · exact .inr ⟨b,Nat.le_refl _,bt,⟨.empty,.empty,ServiceTrace.During.empty,LibFoot.Above.nil⟩,y,cur,atY,result⟩
    exact ih b (by omega) bt (by omega) y _ atY next again

theorem online (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (send : TraceSendSegmentDepth) : TracePushOnlineDepth := by
  intro r k i t d j s vs cfg z params run ki it before reach frame access route socket peer
    phase limit safe target room
  obtain ⟨x,path,head,_⟩ := enter (n := d) frame access route socket peer phase reach room
  have pathRun := follow advanceSteps quiet run ki it before path
    (by rw [frame.rip]; decide) (headPc head).2
  have done := Runs.bind pathRun fun m im mt _ atLoop =>
    pushLoop advanceSteps quiet send run (Nat.le_trans ki im) mt atLoop reach head limit safe target room
  refine Runs.finish done ?_
  rintro l il ⟨u,z',last,result⟩ clean depth above
  exact ⟨returnLater before last il result.sp,u,z',last,result.reach,result,clean,depth,above⟩

end SendTrace

theorem tracePushOnlineDepth (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (send : TraceSendSegmentDepth) : TracePushOnlineDepth :=
  SendTrace.online advanceSteps quiet send

end JobChannel.HTTPS.Agent.ServiceElf.Transport
