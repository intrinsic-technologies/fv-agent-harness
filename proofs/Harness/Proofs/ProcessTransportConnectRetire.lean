import Harness.Proofs.ProcessTransportConnectBegin

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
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

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u root : Slot.CPU} {j : Nat} {pad : Word}

structure Closed (r : KernelRun) (k n m t : Nat) (cfg : FilterConfig) (z : Socket)
    (root u : Slot.CPU) : Prop where
  bound : n ≤ m
  linked : Linked r k m t cfg (netClose z) u
  quiet : NoSend r (k+n) (k+m)
  back : DirectBack root u 0x1878
  data : ConnectionData u cfg (netClose z)
  streams : (netClose z).streams = z.streams
  frames : (netClose z).frames = z.frames

theorem Closed.before (h : Closed r k n m t cfg z root u)
    (le : j ≤ n) (quiet : NoSend r (k+j) (k+n)) : Closed r k j m t cfg z root u :=
  { h with bound := Nat.le_trans le h.bound, quiet := quiet.join h.quiet }

theorem Linked.retireQuiet (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (online : z.phase = .online) (access : GlobalAccess s)
    (route : SendRoute s cfg) (endAt : RetiredSocket s u cfg z (pcAt 0x1878))
    (back : DirectBack root u 0x1878) :
    WireFromTls r t ∨ ∃ m, Closed r k n m t cfg z root u := by
  rcases h.walkQuiet p run (endAt.cert rfl) with done|⟨m,le,last,q⟩
  · exact .inl done
  exact .inr ⟨m,le,⟨last.toBoundary,last.toAtCut.close online,last.bound⟩,q,back,
    ⟨access.keep endAt.delta,route.keep endAt.delta (by decide),endAt.atT,endAt.reach⟩,
    endAt.streams,endAt.frames⟩

theorem Linked.closeDead (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (f : Fr s 0xba6 39 [pcAt 0x1878])
    (high : globalEnd+312 ≤ (stackPtr s).toNat) (wait : CloseWait s cfg z)
    (dead : memLoad s.external Global.state 32 = 4) :
    WireFromTls r t ∨ ∃ m u, Closed r k n m t cfg z s u := by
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

theorem Linked.closeFinish (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (f : Fr s 0xc11 36 (closeSaved root pad []))
    (ctx : CloseContext root s) (online : z.phase = .online)
    (access : GlobalAccess s) (route : SendRoute s cfg)
    (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 z.frames.length) :
    WireFromTls r t ∨ ∃ m u, Closed r k n m t cfg z root u := by
  obtain ⟨u,done,_,sp,kept,writes⟩ := ctx.finish f access tx online h.reach
  have back : DirectBack root u 0x1878 := ⟨done.ready,done.rip,sp,kept,writes⟩
  rcases h.retireQuiet p run online access route done back with cut|⟨m,last⟩
  · exact .inl cut
  exact .inr ⟨m,u,last⟩

theorem CloseContext.localPath (h : CloseContext root s) (mem : u.external = s.external)
    (regs : Keep s u [0,3]) : CloseContext root u := by
  refine h.advance (regs 4 (by decide)) ?_ (.same mem)
  intro j ok ne3 _
  have free : ∀ j ∈ preserved, j ≠ 3 → j ∉ ([0,3] : List Reg) := by decide
  exact regs j (free j ok ne3)

theorem Linked.beginClose (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (f : Fr s 0xba6 39 [pcAt 0x1878]) (room : globalEnd+312 ≤ (stackPtr s).toNat)
    (wait : CloseWait s cfg z) (live : memLoad s.external Global.state 32 ≠ 4) :
    let next := if z.q.una.toBitVec == z.q.nxt.toBitVec then 0xbea else 0xbd7
    WireFromTls r t ∨ ∃ m u pad, n < m ∧ Linked r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ Fr u next 36 (closeSaved s pad []) ∧
      CloseContext s u ∧ CloseWait u cfg z := by
  obtain ⟨v,pad,walk,w,ctx,frame⟩ := CloseContext.initial wait f room live
  rcases h.walkQuiet p run walk with done|⟨o,lo,here,pre⟩
  · exact .inl done
  obtain ⟨x,a,call⟩ := startCloseClock (n := 30) frame
  rcases here.readTime p run view dispatch frame call with done|⟨l,b,y,value,lt,link,mid,back⟩
  · exact .inl done
  obtain ⟨u,path,fx,wx,_,keep⟩ := (w.clock call back).timer back.frame
  rcases link.walkQuiet p run path.walk with done|⟨m,le,last,post⟩
  · exact .inl done
  exact .inr ⟨m,u,pad,by omega,last,pre.join (mid.join post),fx,
    (ctx.clock back).localPath path.mem keep,wx⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
