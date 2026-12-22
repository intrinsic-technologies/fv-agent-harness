import Harness.Proofs.ProcessTransportConnectControlBack
import Harness.Proofs.ProcessTransportConnectTick
import Harness.Proofs.ProcessTransportRecvControl

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v root : Slot.CPU} {pad : Word} {ok : Bool} {win : UInt16} {peer : Peer}

theorem SendResult.syn (res : SendResult u v 0x392 (connectSaved root pad []) cfg true)
    (wait : ConnectWait u cfg z) (w : UInt16) : SocketAt v (sendSyn cfg z w) := by
  have active : z.phase ≠ .idle := by rcases wait.phase with h|h <;> simp [h]
  have tx := res.tx
  rw [wait.socket.tx] at tx
  change memLoad v.external Global.net_stats 64 = BitVec.ofNat 64 z.frames.length + 1 at tx
  refine ⟨?_,?_,fun _ => res.port.trans (wait.socket.port active),
    fun _ => res.iss.trans (wait.socket.iss active),fun _ => res.queue ?_ (wait.socket.syn wait.phase),?_⟩
  · simp only [sendSyn,List.length_append,List.length_cons,List.length_nil]
    exact tx.trans (BitVec.ofNat_add z.frames.length 1).symm
  · change memLoad v.external Global.state 32 = 1
    have st := wait.socket.state
    rw [res.state]
    rcases wait.phase with h|h <;> rw [h] at st <;> exact st
  · exact Nat.zero_le _
  · intro bad
    cases bad

theorem Linked.connectAfterSyn
    (h : Linked r k n t cfg (if ok then sendSyn cfg z win else z) v)
    (p : Horizon r k t) (run : Simulates r k t) (atS : ConnectPoint root s pad cfg z 0x37e)
    (call : ControlCall s u 35 (connectSaved root pad []) 0x392 z.seed.sequence.toBitVec 2)
    (wait : ConnectWait u cfg z) (res : SendResult u v 0x392 (connectSaved root pad []) cfg ok) :
    WireFromTls r t ∨ ∃ m w, n ≤ m ∧ Linked r k m t cfg (if ok then sendSyn cfg z win else z) w ∧
      NoSend r (k+n) (k+m) ∧
      (ConnectBack root w cfg (if ok then sendSyn cfg z win else z) ∨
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
    rcases h.walkQuiet p run (path.walk.join exit.path) with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,q,.inl ⟨exit.direct,wait.active,.inl neg⟩⟩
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
    rcases h.walkQuiet p run retry.path with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,q,.inr ⟨rfl,retry.frame,wc,by rw [retry.sp,sp,depth],room,ww⟩⟩

theorem Linked.closeAfterFin
    (h : Linked r k n t cfg (if ok then _root_.Harness.Proofs.Headline.Transport.control cfg z
      peer.rcvNxt peer.window true else z) v)
    (p : Horizon r k t) (run : Simulates r k t) (atS : ClosePoint root s pad cfg z 0xbfd)
    (call : ControlCall s u 35 (closeSaved root pad []) 0xc11 z.q.nxt.toBitVec 17)
    (wait : CloseWait u cfg z) (res : SendResult u v 0xc11 (closeSaved root pad []) cfg ok) :
    WireFromTls r t ∨ ∃ m w, Closed r k n m t cfg
      (if ok then _root_.Harness.Proofs.Headline.Transport.control cfg z
        peer.rcvNxt peer.window true else z) root w := by
  obtain ⟨frame,sp,kept,writes⟩ :=
    call.restore atS.frame atS.context.room res.frame res.sp res.saved res.writes
  have ctx := atS.context.callee sp kept writes
  have socket := res.control wait.reach wait.socket wait.phase peer.rcvNxt peer.window true
  exact h.closeFinish p run frame ctx (by cases ok; exact wait.phase; rfl)
    res.access res.route socket.tx

end JobChannel.HTTPS.Agent.ServiceElf.Transport
