import Harness.Proofs.ProcessTransportConnectControlBack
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
variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u root : Slot.CPU} {j : Nat} {pad : Word}

structure JournalClosed (start : Nat) (r : KernelRun) (k n m t : Nat) (cfg : FilterConfig) (z : Socket)
    (root u : Slot.CPU) : Prop where
  bound : n ≤ m
  linked : JournalLinked start r k m t cfg (netClose z) u
  quiet : NoSend r (k+n) (k+m)
  back : DirectBack root u 0x1878
  data : ConnectionData u cfg (netClose z)
  streams : (netClose z).streams = z.streams
  frames : (netClose z).frames = z.frames

theorem JournalClosed.before (h : JournalClosed start r k n m t cfg z root u)
    (le : j ≤ n) (quiet : NoSend r (k+j) (k+n)) : JournalClosed start r k j m t cfg z root u :=
  { h with bound := Nat.le_trans le h.bound, quiet := quiet.join h.quiet }

theorem JournalLinked.retireQuiet (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (_online : z.phase = .online) (access : GlobalAccess s)
    (route : SendRoute s cfg) (endAt : RetiredSocket s u cfg z (pcAt 0x1878))
    (back : DirectBack root u 0x1878) :
    JournalCut r start t ∨ ∃ m, JournalClosed start r k n m t cfg z root u := by
  rcases h.walkQuiet p run (endAt.cert rfl) (by rw [back.rip]; decide) with done|⟨m,le,last,q⟩
  · exact .inl done
  exact .inr ⟨m,le,last.model endAt.reach,q,back,
    ⟨access.keep endAt.delta,route.keep endAt.delta (by decide),endAt.atT,endAt.reach⟩,
    endAt.streams,endAt.frames⟩

theorem JournalLinked.closeDead (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (f : Fr s 0xba6 39 [pcAt 0x1878])
    (high : globalEnd+312 ≤ (stackPtr s).toNat) (wait : CloseWait s cfg z)
    (dead : memLoad s.external Global.state 32 = 4) :
    JournalCut r start t ∨ ∃ m u, JournalClosed start r k n m t cfg z s u := by
  obtain ⟨u,done,sp,keep⟩ := deadClose f (Nat.lt_of_lt_of_le (by decide) f.wide)
    wait.access wait.socket wait.phase wait.reach dead
  have saved : Kept s u := by
    have free : ∀ j ∈ preserved, j ∉ ([0,4] : List Reg) := by decide
    exact fun j ok => keep j (free j ok)
  have back : DirectBack s u 0x1878 :=
    ⟨done.ready,done.rip,sp,saved,done.protect (by omega)⟩
  rcases h.retireQuiet p run wait.phase wait.access wait.route done back with cut|⟨m,last⟩
  · exact .inl cut
  exact .inr ⟨m,u,last⟩

theorem JournalLinked.closeFinish (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (f : Fr s 0xc11 36 (closeSaved root pad []))
    (ctx : CloseContext root s) (online : z.phase = .online)
    (access : GlobalAccess s) (route : SendRoute s cfg)
    (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 z.frames.length) :
    JournalCut r start t ∨ ∃ m u, JournalClosed start r k n m t cfg z root u := by
  obtain ⟨u,done,_,sp,kept,writes⟩ := ctx.finish f access tx online h.reach
  have back : DirectBack root u 0x1878 := ⟨done.ready,done.rip,sp,kept,writes⟩
  rcases h.retireQuiet p run online access route done back with cut|⟨m,last⟩
  · exact .inl cut
  exact .inr ⟨m,u,last⟩

theorem JournalLinked.beginClose (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (f : Fr s 0xba6 39 [pcAt 0x1878]) (room : globalEnd+312 ≤ (stackPtr s).toNat)
    (wait : CloseWait s cfg z) (live : memLoad s.external Global.state 32 ≠ 4) :
    let next := if z.q.una.toBitVec == z.q.nxt.toBitVec then 0xbea else 0xbd7
    JournalCut r start t ∨ ∃ m u pad, n < m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ Fr u next 36 (closeSaved s pad []) ∧
      CloseContext s u ∧ CloseWait u cfg z := by
  obtain ⟨v,pad,walk,w,ctx,frame⟩ := CloseContext.initial wait f room live
  rcases h.walkQuiet p run walk (by rw [frame.rip]; decide) with done|⟨o,lo,here,pre⟩
  · exact .inl done
  obtain ⟨x,a,call⟩ := startCloseClock (n := 30) frame
  rcases here.readTime p run view dispatch frame call with done|⟨l,b,y,value,lt,link,mid,back⟩
  · exact .inl done
  obtain ⟨u,path,fx,wx,_,keep⟩ := (w.clock call back).timer back.frame
  rcases link.walkQuiet p run path.walk (by rw [fx.rip]; split <;> decide) with done|⟨m,le,last,post⟩
  · exact .inl done
  exact .inr ⟨m,u,pad,by omega,last,pre.join (mid.join post),fx,
    (ctx.clock back).localPath path.mem keep,wx⟩

end

section
variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z z' : Socket}
    {s u v root : Slot.CPU} {j : Nat} {pad : Word}

theorem JournalLinked.closeTick (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (atS : ClosePoint root s pad cfg z 0xbd7) :
    JournalCut r start t ∨ ∃ m u, n < m ∧ NoSend r (k+n) (k+m) ∧
      ((JournalLinked start r k m t cfg z u ∧ ClosePoint root u pad cfg z 0xbea) ∨
       (∃ v, JournalLinked start r k m t cfg z v ∧ ClosePoint root u pad cfg z 0xbe1 ∧
         EnterPoll u v 0xbe6 0 (closeSaved root pad []) ∧ CloseWait v cfg z)) := by
  obtain ⟨x,a,call⟩ := readCloseClock (n := 30) atS.frame
  rcases h.readTime p run view dispatch atS.frame call with done|⟨l,b,y,value,lt,here,pre,back⟩
  · exact .inl done
  obtain ⟨u,path,frame,active,regs⟩ := (atS.active.clock call back).deadline back.frame
  have ctx := (atS.context.clock back).same path.mem regs
  rcases here.walkQuiet p run path.walk (by rw [frame.rip]; split <;> decide) with done|⟨o,le,link,mid⟩
  · exact .inl done
  by_cases before : (gpr y 0).toNat < (gpr y 3).toNat
  · rw [ite_eq_left before] at frame
    obtain ⟨v,enter,w,_⟩ := active.poll (n := 0) frame
    rcases link.stepQuiet p run enter.cert (by rw [enter.frame.rip]; decide) with done|⟨m,hi,last,post⟩
    · exact .inl done
    exact .inr ⟨m,u,by omega,pre.join (mid.join post),
      .inr ⟨v,last,⟨frame,ctx,active⟩,enter,w⟩⟩
  · rw [ite_eq_right before] at frame
    exact .inr ⟨o,u,by omega,pre.join mid,.inl ⟨link,frame,ctx,active⟩⟩

theorem JournalLinked.closeAfterPoll (h : JournalLinked start r k n t cfg z' v) (p : Horizon r k t)
    (run : Simulates r k t) (atS : ClosePoint root s pad cfg z 0xbe1)
    (enter : EnterPoll s u 0xbe6 0 (closeSaved root pad []))
    (resp : Poll.Online u v 0xbe6 (closeSaved root pad []) cfg z z') :
    JournalCut r start t ∨ ∃ m w, n ≤ m ∧ JournalLinked start r k m t cfg z' w ∧
      NoSend r (k+n) (k+m) ∧
      (ClosePoint root w pad cfg z' 0xbea ∨ ClosePoint root w pad cfg z' 0xbd7) := by
  obtain ⟨w,⟨path,endAt⟩|⟨path,next⟩⟩ := atS.afterPoll enter resp
  · rcases h.walkQuiet p run path.walk (by rw [path.ip]; decide) with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,q,.inl endAt⟩
  · rcases h.walkQuiet p run path.walk (by rw [path.ip]; decide) with done|⟨m,le,last,q⟩
    · exact .inl done
    exact .inr ⟨m,w,le,last,q,.inr next⟩

end

section
variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}
    {s root : Slot.CPU} {pad : Word}

theorem JournalLinked.closeChoice (h : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (atS : ClosePoint root s pad cfg z 0xbea) :
    JournalCut r start t ∨ (∃ m u, JournalClosed start r k n m t cfg z root u) ∨
      ∃ m u v peer, n ≤ m ∧ JournalLinked start r k m t cfg z v ∧ NoSend r (k+n) (k+m) ∧
        ClosePoint root u pad cfg z 0xbfd ∧
        ControlCall u v 35 (closeSaved root pad []) 0xc11 z.q.nxt.toBitVec 17 ∧
        CloseWait v cfg z ∧ SendArgs v (finStamp z peer) [] ∧ StampAt v (finStamp z peer) ∧
        Segment cfg z (.fin peer.rcvNxt peer.window)
          (JobChannel.Network.TCP.packet cfg (finStamp z peer) []) := by
  rcases atS.active.finish (n := 0) atS.frame with
    ⟨_,u,path,frame,active,regs⟩|⟨_,u,v,peer,path,regs,call,active,_,args,stamp,seg⟩
  · rcases h.walkQuiet p run path.walk (by rw [frame.rip]; decide) with done|⟨l,le,link,q⟩
    · exact .inl done
    rcases link.closeFinish p run frame (atS.context.same path.mem regs) active.phase
        active.access active.route active.socket.tx with done|⟨m,v,last⟩
    · exact .inl done
    exact .inr (.inl ⟨m,v,last.before le q⟩)
  · have frame : Fr u 0xbfd 36 (closeSaved root pad []) :=
      ⟨path.mapped,atS.frame.wide,path.ready,path.ip,atS.frame.bank.same (congrFun regs 4) path.mem⟩
    rcases h.walkQuiet p run (path.walk.join call.path) (by rw [call.frame.rip]; decide) with done|⟨m,le,link,q⟩
    · exact .inl done
    exact .inr (.inr ⟨m,u,v,peer,le,link,q,
      ⟨frame,atS.context.same path.mem regs,atS.active.same path.mem⟩,call,active,args,stamp,seg⟩)

end

end JobChannel.HTTPS.Agent.ServiceElf.Transport
