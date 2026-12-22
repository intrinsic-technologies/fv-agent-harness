import Harness.Proofs.ProcessTransportRecvLink

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (WireFromTls)
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {s u a b root : Slot.CPU} {z z' : Socket} {p : Peer} {vs : List Word}
    {env : Secure.Environment Slot.Mem}
variable {depth : Nat}

theorem Tail.complete (h : Tail root s 0xeda depth (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t)
    (link : Linked r k n t cfg z s)
    (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    Result r k n t cfg z root s vs := by
  obtain ⟨u,path,f,sp,mem,_,saved⟩ := h.returned
  rcases link.walkQuiet cut sim path with done | ⟨m,le,next,quiet⟩
  · exact .inl done
  · exact .inr ⟨m,u,z,le,next,⟨f,sp,saved,.refl _,online,⟨p,net.same link.reach mem⟩⟩,
      fun d => by unfold Dead; rw [mem]; exact d,quiet,Writes.same mem⟩

theorem Updated.socket (h : Updated s u vs cfg z z' p) (online : z.phase = .online) :
    Poll.Preserved z z' ∧ z'.phase = .online := by
  rcases h.model with rfl|rfl
  · exact ⟨.refl _,online⟩
  · exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem Tail.advertise (h : Tail root s 0xec2 36 (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : Calls env r k t cfg)
    (link : Linked r k n t cfg z s) (online : z.phase = .online)
    (net : NetworkAt s cfg z p) : Result r k n t cfg z root s vs := by
  obtain ⟨a,call,args,stamp,na,_,state⟩ := h.update link.reach online net
  rcases link.walkQuiet cut sim call.path with done | ⟨j,nj,atSend,qj⟩
  · exact .inl done
  rcases calls.update atSend call.frame na online args stamp
    (Segment.update online p.rcvNxt p.window) with done | ⟨l,u,z',jl,atRet,ret,ql⟩
  · exact .inl done
  obtain ⟨same,on⟩ := ret.socket online
  obtain ⟨q,nu⟩ := ret.access
  obtain ⟨v,path,mem,tail,_⟩ := h.updated call ret.frame ret.sp ret.saved
  rcases atRet.walkQuiet cut sim path with done | ⟨m,lm,atExit,qm⟩
  · exact .inl done
  have dead : Dead s → Dead v := by
    unfold Dead
    intro d
    rw [mem]
    exact ret.dead (state.trans d)
  have dep := h.depth
  have size := call.depth
  have w₁ : Output root s a := Writes.stack call.delta (by omega) (by omega)
  have w₂ : Output root a u := Writes.callee ret.writes.change ret.writes.gap ret.writes.guard (by omega) (by omega)
  exact (tail.complete cut sim atExit on (nu.same atRet.reach mem)).prepend
    (by omega) same dead (qj.join (ql.join qm)) (w₁.join (w₂.join (.same mem)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
