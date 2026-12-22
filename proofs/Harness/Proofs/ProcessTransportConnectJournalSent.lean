import Harness.Proofs.ProcessTransportConnectSent
import Harness.Proofs.ProcessTransportConnectResults
import Harness.Proofs.ProcessTransportConnectJournalTick
import Harness.Proofs.ProcessTransportConnectJournalClose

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
    {s u v root : Slot.CPU} {pad : Word} {ok : Bool} {win : UInt16} {peer : Peer}

theorem JournalLinked.connectAfterSyn
    (h : JournalLinked start r k n t cfg (if ok then sendSyn cfg z win else z) v)
    (p : Horizon r k t) (run : Simulates r k t) (atS : ConnectPoint root s pad cfg z 0x37e)
    (call : ControlCall s u 35 (connectSaved root pad []) 0x392 z.seed.sequence.toBitVec 2)
    (wait : ConnectWait u cfg z) (res : SendResult u v 0x392 (connectSaved root pad []) cfg ok) :
    JournalCut r start t ∨ ∃ m w, n ≤ m ∧ JournalLinked start r k m t cfg (if ok then sendSyn cfg z win else z) w ∧
      NoSend r (k+n) (k+m) ∧
      (JournalConnectBack r (k+m) root w cfg (if ok then sendSyn cfg z win else z) ∨
       ((if ok then sendSyn cfg z win else z).phase = .sentSyn ∧
        ConnectPoint root w pad cfg (if ok then sendSyn cfg z win else z) 0x3ac)) := by
  have room := atS.room
  have depth := atS.depth
  obtain ⟨frame,sp,kept,writes⟩ := call.restore atS.frame (by omega) res.frame res.sp res.saved res.writes
  have ctx := atS.context.callee sp kept writes (by omega)
  cases ok
  · obtain ⟨x,path,regs⟩ := synReturn ⟨frame.mapped,frame.ready,frame.wide,frame.rip⟩
    have fail : (dword v 0).msb = true := by rw [dword,res.status]; rfl
    rw [fail] at path
    have next := ctx.same path.mem (congrFun regs 4) (congrFun regs 12) (congrFun regs 13)
    have fx : Fr x 0x3e4 36 (connectSaved root pad []) :=
      ⟨path.mapped,frame.wide,path.ready,path.ip,frame.bank.same (congrFun regs 4) path.mem⟩
    obtain ⟨w,exit,neg,_⟩ := next.fail fx
    rcases h.walkQuiet p run (path.walk.join exit.path) (by rw [exit.rip]; decide) with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,q,.inl (.failed exit.direct wait.active neg)⟩
  · have good : (dword v 0).msb = false := by rw [dword,res.status]; rfl
    obtain ⟨w,retry⟩ := afterSyn frame res.access h.reach (res.syn wait win) good
    have wc : ConnectContext root w :=
      ⟨by rw [retry.sp,ctx.sp],(retry.kept 12 (by decide)).trans ctx.r12,
        (retry.kept 13 (by decide)).trans ctx.r13,ctx.writes.join (retry.protect (by omega))⟩
    have ww : ConnectWait w cfg (sendSyn cfg z win) := by
      refine ⟨⟨retry.access,res.route.keep retry.delta (by decide),retry.socket,h.reach⟩,
        ?_,.inr rfl,fun bad => by cases bad⟩
      rw [loadBefore retry.delta _ _ (by decide) (by decide),res.rcvLen]
      exact wait.size
    rcases h.walkQuiet p run retry.path (by rw [retry.frame.rip]; decide) with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,q,.inr ⟨rfl,retry.frame,wc,by rw [retry.sp,sp,depth],room,ww⟩⟩

theorem JournalLinked.closeAfterFin
    (h : JournalLinked start r k n t cfg (if ok then _root_.Harness.Proofs.Headline.Transport.control cfg z
      peer.rcvNxt peer.window true else z) v)
    (p : Horizon r k t) (run : Simulates r k t) (atS : ClosePoint root s pad cfg z 0xbfd)
    (call : ControlCall s u 35 (closeSaved root pad []) 0xc11 z.q.nxt.toBitVec 17)
    (wait : CloseWait u cfg z) (res : SendResult u v 0xc11 (closeSaved root pad []) cfg ok) :
    JournalCut r start t ∨ ∃ m w, JournalClosed start r k n m t cfg
      (if ok then _root_.Harness.Proofs.Headline.Transport.control cfg z
        peer.rcvNxt peer.window true else z) root w := by
  obtain ⟨frame,sp,kept,writes⟩ :=
    call.restore atS.frame atS.context.room res.frame res.sp res.saved res.writes
  have ctx := atS.context.callee sp kept writes
  have socket := res.control wait.reach wait.socket wait.phase peer.rcvNxt peer.window true
  exact h.closeFinish p run frame ctx (by cases ok; exact wait.phase; rfl)
    res.access res.route socket.tx

end

section
variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z z' : Socket}
    {s u : Slot.CPU} {seed : Seed}

theorem JournalClosed.returned (out : JournalClosed start r k n m t cfg z' s u)
    (h : JournalLinked start r k n t cfg z s) (entry : Fr s 0xba6 39 [pcAt 0x1878])
    (online : z.phase = .online) (same : Poll.Preserved z z') :
    n < m ∧ JournalLinked start r k m t cfg (netClose z') u ∧ NoSend r (k+n) (k+m) ∧
      CloseBack s u cfg z (netClose z') := by
  obtain ⟨streams,pending⟩ := same.retire online
  refine ⟨Nat.lt_of_le_of_ne out.bound ?_,out.linked,out.quiet,out.back,out.data,rfl,streams,pending⟩
  intro eq
  subst m
  have clash : pcAt 0xba6 = pcAt 0x1878 := entry.rip.symm.trans
    (h.agree.regs.rip.trans (out.linked.agree.regs.rip.symm.trans out.back.rip))
  exact absurd clash (by decide)

theorem JournalLinked.closeStart (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (entry : Fr s 0xba6 39 [pcAt 0x1878]) (room : globalEnd+312 ≤ (stackPtr s).toNat)
    (wait : CloseWait s cfg z) :
    JournalCut r start t ∨ (∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      NoSend r (k+n) (k+m) ∧ CloseBack s u cfg z z') ∨
      ∃ m u pad, n < m ∧ JournalLinked start r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧
        (ClosePoint s u pad cfg z 0xbea ∨ ClosePoint s u pad cfg z 0xbd7) := by
  by_cases dead : memLoad s.external Global.state 32 = 4
  · rcases h.closeDead p run entry room wait dead with done|⟨m,u,out⟩
    · exact .inl done
    exact .inr (.inl ⟨m,u,netClose z,out.returned h entry wait.phase (.refl z)⟩)
  rcases h.beginClose p run view dispatch entry room wait dead with
    done|⟨m,u,pad,lt,link,q,frame,ctx,active⟩
  · exact .inl done
  refine .inr (.inr ⟨m,u,pad,lt,link,q,?_⟩)
  cases drained : z.q.una.toBitVec == z.q.nxt.toBitVec with
  | true =>
    rw [drained] at frame
    exact .inl ⟨frame,ctx,active⟩
  | false =>
    rw [drained] at frame
    exact .inr ⟨frame,ctx,active⟩

theorem JournalLinked.connectStart {prior : Seed}
    (h : JournalLinked start r k n t cfg (netConnect z prior) s)
    (p : Horizon r k t) (run : Simulates r k t) (view : ViewAt r k t)
    (dispatch : Dispatches r k t) (entry : Fr s 0x2a3 41 [pcAt 0x1568])
    (room : globalEnd+328 ≤ (stackPtr s).toNat) (idle : z.phase = .idle)
    (data : ConnectionData s cfg z) :
    JournalCut r start t ∨ ∃ m u seed, n < m ∧ JournalLinked start r k m t cfg (netConnect z seed) u ∧
      NoSend r (k+n) (k+m) ∧
      (JournalConnectBack r (k+m) s u cfg (netConnect z seed) ∨
       ∃ pad, ConnectPoint s u pad cfg (netConnect z seed) 0x36c) := by
  rcases h.beginConnect p run view dispatch entry room idle data with
    done|⟨l,v,seed,lt,here,pre,⟨back,fail⟩|⟨pad,frame,ctx,depth,wait,_,_⟩⟩
  · exact .inl done
  · exact .inr ⟨l,v,seed,lt,here,pre,.inl (.failed back (by simp [netConnect]) fail)⟩
  rcases here.startDeadline p run view dispatch frame ctx depth room wait with
    done|⟨m,u,hi,last,post,f,c,d,w⟩
  · exact .inl done
  exact .inr ⟨m,u,seed,by omega,last,pre.join post,.inr ⟨pad,f,c,d,room,w⟩⟩

end

end JobChannel.HTTPS.Agent.ServiceElf.Transport
