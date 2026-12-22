import Harness.Proofs.ProcessTransportConnectTick
import Harness.Proofs.ProcessTransportConnectJournalBegin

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
variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z z' : Socket}
    {s u v root : Slot.CPU} {pad : Word}

structure JournalConnectBack (r : KernelRun) (i : Nat) (root s : Slot.CPU)
    (cfg : FilterConfig) (z : Socket) : Prop extends ConnectBack root s cfg z where
  returned : gpr s 0 = 0 → serviceUser r (i-1) = true

theorem JournalConnectBack.failed {i : Nat} (back : DirectBack root s 0x1568)
    (active : z.phase ≠ .idle) (fail : gpr s 0 = 0xffffffff) :
    JournalConnectBack r i root s cfg z :=
  ⟨⟨back,active,.inl fail⟩,fun ok => False.elim ((by decide : (0xffffffff : Word) ≠ 0)
    (fail.symm.trans ok))⟩

theorem JournalLinked.connectTick (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (atS : ConnectPoint root s pad cfg z 0x36c) :
    JournalCut r start t ∨ ∃ m u, n < m ∧ JournalLinked start r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧
      (JournalConnectBack r (k+m) root u cfg z ∨ ConnectPoint root u pad cfg z 0x37e ∨
        (z.phase = .sentSyn ∧ ConnectPoint root u pad cfg z 0x3ac)) := by
  obtain ⟨x,a,call⟩ := readConnectClock (n := 30) atS.frame
  rcases h.readTime p run view dispatch atS.frame call with done|⟨l,b,y,value,lt,here,pre,back⟩
  · exact .inl done
  obtain ⟨ctx,dist⟩ := atS.context.clock atS.depth atS.room back
  obtain ⟨u,wait,_,_,sp,kept,choice⟩ := (atS.wait.clock call back).decideNext back.frame
  have depth : (stackPtr u).toNat+40 = (stackPtr root).toNat := by rw [sp,dist]
  have next := fun mem : u.external = y.external =>
    ctx.same mem sp (kept 12 (by decide)) (kept 13 (by decide))
  rcases choice with ⟨_,path,frame⟩|⟨_,_,⟨_,path,frame⟩|⟨sent,_,path,frame⟩⟩
  · obtain ⟨v,exit,fail,_,_⟩ := (next path.mem).timeout
      (Nat.le_trans (Nat.le_add_right _ _) atS.room) wait.access frame
    rcases here.walkQuiet p run (path.walk.join exit.path) (by rw [exit.rip]; decide) with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,v,by omega,last,pre.join q,.inl (.failed exit.direct wait.active fail)⟩
  · rcases here.walkQuiet p run path.walk (by rw [frame.rip]; decide) with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,last,pre.join q,.inr (.inl ⟨frame,next path.mem,depth,atS.room,wait⟩)⟩
  · rcases here.walkQuiet p run path.walk (by rw [frame.rip]; decide) with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,last,pre.join q,
      .inr (.inr ⟨sent,frame,next path.mem,depth,atS.room,wait⟩)⟩

theorem JournalLinked.connectAsk (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (atS : ConnectPoint root s pad cfg z 0x37e) :
    JournalCut r start t ∨ ∃ m u win, n ≤ m ∧ JournalLinked start r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧
      ControlCall s u 35 (connectSaved root pad []) 0x392 z.seed.sequence.toBitVec 2 ∧
      ConnectWait u cfg z ∧ SendArgs u (synStamp z win) [] ∧ StampAt u (synStamp z win) ∧
      Segment cfg z (.syn win) (JobChannel.Network.TCP.packet cfg (synStamp z win) []) := by
  have w := atS.wait
  obtain ⟨u,win,call,_,_,_,args,stamp,seg⟩ := enterSyn (n := 16) atS.frame
    w.access w.reach w.socket w.route w.phase w.size
  rcases h.walkQuiet p run call.path (by rw [call.frame.rip]; decide) with done|⟨m,le,link,q⟩
  · exact .inl done
  exact .inr ⟨m,u,win,le,link,q,call,w.stack call.delta call.lower (call.kept 14 (by decide)),
    args,stamp,seg⟩

theorem JournalLinked.connectPollCall (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (atS : ConnectPoint root s pad cfg z 0x3ac) :
    JournalCut r start t ∨ ∃ m u, n < m ∧ JournalLinked start r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧
      EnterPoll s u 0x3b1 0 (connectSaved root pad []) ∧ ConnectWait u cfg z := by
  obtain ⟨u,call⟩ := connectPoll (n := 0) atS.frame
  have low : floor ≤ (stackPtr s).toNat-8 := by
    have dep : (stackPtr u).toNat + 8 = (stackPtr s).toNat := call.push.rsp
    have high := call.frame.bank.free.low
    omega
  rcases h.stepQuiet p run call.cert (by rw [call.frame.rip]; decide) with done|⟨m,lt,link,q⟩
  · exact .inl done
  exact .inr ⟨m,u,lt,link,q,call,atS.wait.stack call.spill low (call.call.keep 14 (by decide))⟩

theorem JournalLinked.connectAfterPoll (h : JournalLinked start r k n t cfg z' v) (p : Horizon r k t)
    (run : Simulates r k t) (atS : ConnectPoint root s pad cfg z 0x3ac)
    (enter : EnterPoll s u 0x3b1 0 (connectSaved root pad []))
    (resp : Poll.Opening u v (connectSaved root pad []) cfg z z') :
    JournalCut r start t ∨ ∃ m w, n ≤ m ∧ JournalLinked start r k m t cfg z' w ∧ NoSend r (k+n) (k+m) ∧
      (JournalConnectBack r (k+m) root w cfg z' ∨ ConnectPoint root w pad cfg z' 0x36c) := by
  have depth := atS.depth
  have room := atS.room
  rcases enter.opening atS.frame (by omega) (by omega) atS.context resp with
    ⟨w,exit,status⟩|⟨_,w,path,frame,ctx,wait,sp,_,_⟩
  · rcases h.networkExit p run exit.path (by rw [exit.rip]; decide)
        (by rw [resp.frame.rip,exit.rip]; decide) with done|⟨m,le,last,q,user⟩
    · exact .inl done
    have active : z'.phase ≠ .idle := by rcases resp.phase with e|e <;> simp [e]
    exact .inr ⟨m,w,Nat.le_of_lt le,last,q,.inl ⟨⟨exit.direct,active,status⟩,fun _ => user⟩⟩
  · rcases h.walkQuiet p run path.walk (by rw [frame.rip]; decide) with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,q,.inr ⟨frame,ctx,by rw [sp,depth],room,wait⟩⟩

end

end JobChannel.HTTPS.Agent.ServiceElf.Transport
