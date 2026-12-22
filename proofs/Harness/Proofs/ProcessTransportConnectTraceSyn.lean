import Harness.Proofs.ProcessTransportConnectTraceClock
import Harness.Proofs.ProcessTransportConnectTraceRetry
import Harness.Proofs.ProcessTransportConnectTraceResult
import Harness.Proofs.ProcessTransportConnectSent

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame
open Kernel.Spec.Guarantees Secure JobChannel.Network.Fixture
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ProcessScrub (CertQuiet ServiceQuiet)
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t start i : Nat} {cfg : FilterConfig} {z z' : Socket}
    {s u v root : Slot.CPU} {pad : Word} {win : UInt16} {ok : Bool}

theorem Here.connectTick (h : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet)
    (atS : ConnectPoint root s pad cfg z 0x36c) :
    LowCut r k t start ∨ ∃ m u, i < m ∧ Here r k t start m cfg z u ∧
      (ConnectBack root u cfg z ∨ ConnectPoint root u pad cfg z 0x37e ∨
        (z.phase = .sentSyn ∧ ConnectPoint root u pad cfg z 0x3ac)) := by
  have high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat := by
    change globalEnd + 48 ≤ (stackPtr s).toNat
    have room := atS.room
    have dep := atS.depth
    omega
  obtain ⟨x,a,call,pre⟩ := readConnectClockProtected (n := 30) atS.frame high
  rcases h.readTime run walk atS.frame call pre high with done|⟨l,b,y,value,lt,here,back⟩
  · exact .inl done
  obtain ⟨ctx,dist⟩ := atS.context.clock atS.depth atS.room back
  obtain ⟨u,wait,_,_,sp,kept,choice⟩ := openingNext (atS.wait.clock call back) back.frame
  have depth : (stackPtr u).toNat+40 = (stackPtr root).toNat := by rw [sp,dist]
  have next := fun mem : u.external = y.external =>
    ctx.same mem sp (kept 12 (by decide)) (kept 13 (by decide))
  rcases choice with ⟨_,path,frame⟩|⟨_,_,⟨_,path,frame⟩|⟨sent,_,path,frame⟩⟩
  · obtain ⟨v,tail,exit,fail,_,_⟩ := timeout (next path.mem)
      (Nat.le_trans (Nat.le_add_right _ _) atS.room) wait.access frame
    rcases here.walk run walk (path.safe.join tail) exit.rip with done|⟨m,le,last⟩
    · exact .inl done
    exact .inr ⟨m,v,by omega,last,.inl ⟨exit.direct,wait.active,.inl fail⟩⟩
  · rcases here.walk run walk path.safe frame.rip with done|⟨m,le,last⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,last,.inr (.inl ⟨frame,next path.mem,depth,atS.room,wait⟩)⟩
  · rcases here.walk run walk path.safe frame.rip with done|⟨m,le,last⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,last,
      .inr (.inr ⟨sent,frame,next path.mem,depth,atS.room,wait⟩)⟩

theorem Here.connectAfterSyn
    (h : Here r k t start i cfg (if ok then sendSyn cfg z win else z) v)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet) (atS : ConnectPoint root s pad cfg z 0x37e)
    (call : ControlCall s u 35 (connectSaved root pad []) 0x392 z.seed.sequence.toBitVec 2)
    (wait : ConnectWait u cfg z) (res : SendResult u v 0x392 (connectSaved root pad []) cfg ok) :
    LowCut r k t start ∨ ∃ m w, i ≤ m ∧ Here r k t start m cfg (if ok then sendSyn cfg z win else z) w ∧
      (ConnectBack root w cfg (if ok then sendSyn cfg z win else z) ∨
       ((if ok then sendSyn cfg z win else z).phase = .sentSyn ∧
        ConnectPoint root w pad cfg (if ok then sendSyn cfg z win else z) 0x3ac)) := by
  have room := atS.room
  have depth := atS.depth
  obtain ⟨frame,sp,kept,writes⟩ := call.restore atS.frame (by omega) res.frame res.sp res.saved res.writes
  have ctx := atS.context.callee sp kept writes (by omega)
  cases ok
  · obtain ⟨x,path,regs⟩ := protectedSynReturn ⟨frame.mapped,frame.ready,frame.wide,frame.rip⟩
    have fail : (dword v 0).msb = true := by rw [dword,res.status]; rfl
    rw [fail] at path
    have next := ctx.same path.mem (congrFun regs 4) (congrFun regs 12) (congrFun regs 13)
    have fx : Fr x 0x3e4 36 (connectSaved root pad []) :=
      ⟨path.mapped,frame.wide,path.ready,path.ip,frame.bank.same (congrFun regs 4) path.mem⟩
    obtain ⟨w,tail,exit,neg,_⟩ := failure next fx
    rcases h.walk run walk (path.safe.join tail) exit.rip with done|⟨m,le,last⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,.inl ⟨exit.direct,wait.active,.inl neg⟩⟩
  · have good : (dword v 0).msb = false := by rw [dword,res.status]; rfl
    obtain ⟨w,path,retry⟩ := protectedAfterSyn frame res.access h.reach (res.syn wait win) good
    have wc : ConnectContext root w :=
      ⟨by rw [retry.sp,ctx.sp],(retry.kept 12 (by decide)).trans ctx.r12,
        (retry.kept 13 (by decide)).trans ctx.r13,ctx.writes.join (retry.protect (by omega))⟩
    have ww : ConnectWait w cfg (sendSyn cfg z win) := by
      refine ⟨⟨retry.access,res.route.keep retry.delta (by decide),retry.socket,h.reach⟩,
        ?_,.inr rfl,fun bad => by cases bad⟩
      rw [loadBefore retry.delta _ _ (by decide) (by decide),res.rcvLen]
      exact wait.size
    rcases h.walk run walk path retry.frame.rip with done|⟨m,le,last⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,.inr ⟨rfl,retry.frame,wc,by rw [retry.sp,sp,depth],room,ww⟩⟩

theorem Here.connectAfterPoll (h : Here r k t start i cfg z' v)
    (run : ServiceTrace.Run r k t) (walk : CertQuiet) (atS : ConnectPoint root s pad cfg z 0x3ac)
    (enter : EnterPoll s u 0x3b1 0 (connectSaved root pad []))
    (resp : Poll.Opening u v (connectSaved root pad []) cfg z z') :
    LowCut r k t start ∨ ∃ m w, i ≤ m ∧ Here r k t start m cfg z' w ∧
      (ConnectBack root w cfg z' ∨ ConnectPoint root w pad cfg z' 0x36c) := by
  have depth := atS.depth
  have room := atS.room
  rcases openingResult enter atS.frame (by omega) (by omega) atS.context resp with
    ⟨w,path,exit,status⟩|⟨_,w,path,frame,ctx,wait,sp,_,_⟩
  · rcases h.walk run walk path exit.rip with done|⟨m,le,last⟩
    · exact .inl done
    have active : z'.phase ≠ .idle := by rcases resp.phase with e|e <;> simp [e]
    exact .inr ⟨m,w,le,last,.inl ⟨exit.direct,active,status⟩⟩
  · rcases h.walk run walk path.safe frame.rip with done|⟨m,le,last⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,.inr ⟨frame,ctx,by rw [sp,depth],room,wait⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
