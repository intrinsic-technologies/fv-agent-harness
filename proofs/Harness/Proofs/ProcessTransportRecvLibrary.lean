import Harness.Proofs.ProcessTransportRecvRun

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (WireFromTls bioArguments)
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {s u a b root : Slot.CPU} {z z' : Socket} {p : Peer} {vs : List Word}
    {env : Secure.Environment Slot.Mem}

variable {entry : Slot.CPU}

structure Completed (s u : Slot.CPU) (cfg : FilterConfig) (z z' : Socket) : Prop where
  ready : ReadyToStep u
  rip : u.RIP = stackTop s
  stack : stackPtr u = stackPtr s + 8
  saved : Kept s u
  same : Poll.Preserved z z'
  online : z'.phase = .online
  access : ∃ q, Recv.NetworkAt u cfg z' q
  dead : Dead s → Dead u
  writes : Recv.CallbackOutput s s u

theorem run (cut : Horizon r k t) (sim : Simulates r k t) (calls : Recv.Calls env r k t cfg)
    (link : Linked r k n t cfg z s) (online : z.phase = .online)
    (net : Recv.NetworkAt s cfg z p) (args : bioArguments entry s)
    (here : Http.Cpu.At s 0x1685) (live : Slot.Backed s.external.ram) :
    WireFromTls r t ∨ ∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧ Completed s u cfg z z' ∧ NoSend r (k+n) (k+m) := by
  obtain ⟨limit,safe,w,x,a,start⟩ := fromLibrary args here live
  rcases link.walkQuiet cut sim start.before with done | ⟨j,nj,atClock,qj⟩
  · exact .inl done
  rcases calls.clock start.call atClock with done | ⟨l,b,value,jl,back,edge,reply,ql⟩
  · exact .inl done
  obtain ⟨u,_,path,d,branch⟩ := start.dispatch net.access limit safe edge reply
  rcases back.walkQuiet cut sim path with done | ⟨m,lm,atBranch,qm⟩
  · exact .inl done
  have floorU : floor ≤ (stackPtr s).toNat - 72 := by
    have dist := start.savedArgs.dist
    have room := start.call.room
    omega
  have nu := net.above link.reach d (Nat.le_trans (by decide) floorU)
  have same := SameTransport.above d (Nat.le_trans (by decide) floorU)
  have dead : Dead s → Dead u :=
    fun old => (same.load Global.state 32 (by decide)).trans old
  have spill : Recv.CallbackOutput s s u := Recv.Writes.stack d (by omega) (Nat.le_refl _)
  rcases branch with ⟨ready,ip,sp,kept,_⟩ | ⟨v,call⟩
  · exact .inr ⟨m,u,z,by omega,atBranch,⟨ready,ip,sp,kept,.refl _,online,⟨p,nu⟩,dead,spill⟩,qj.join (ql.join qm)⟩
  have input := call.input args here.ip d
  rcases input.run cut sim calls atBranch online nu with done | ⟨i,y,z',mi,atRet,ret,dead',qi,writes⟩
  · exact .inl done
  obtain ⟨f,result⟩ := call.returned limit safe ret.frame ret.sp ret.saved
  rcases atRet.walkQuiet cut sim result.path with done | ⟨o,io,final,qo⟩
  · exact .inl done
  obtain ⟨q,ny⟩ := ret.access
  have further : Recv.CallbackOutput s u y := Recv.Writes.callback writes call.depth call.dst call.cap
  refine .inr ⟨o,f,z',by omega,final,⟨result.ready,result.rip,result.stack,result.kept,
    ret.same,ret.online,⟨q,ny.same atRet.reach result.mem⟩,?_,spill.join (further.join (.same result.mem))⟩,qj.join (ql.join (qm.join (qi.join qo)))⟩
  intro old
  unfold Dead
  rw [result.mem]
  exact dead' (dead old)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
