import Harness.Proofs.ProcessTransportRecvRepeat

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

theorem Loop.run (h : Loop root s 0xe06 (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : Calls env r k t cfg)
    (link : Linked r k n t cfg z s) (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    Result r k n t cfg z root s vs := by
  suffices go : ∀ fuel j, t < k+j+fuel → ∀ {u : Slot.CPU} {y : Socket} {q : Peer},
      Linked r k j t cfg y u → y.phase = .online → NetworkAt u cfg y q →
      Loop root u 0xe06 (pcAt 0x16e4 :: vs) → Result r k j t cfg y root u vs from
    go (t+1) n (by omega) link online net h
  intro fuel
  induction fuel with
  | zero =>
    intro j bound u y q start
    have := start.bound
    omega
  | succ fuel ih =>
    intro j bound u y q start on nu head
    obtain ⟨v,peer,w,nv,state,writes,branch⟩ := head.step start.reach nu
    rcases start.walkQuiet cut sim w with done | ⟨m,le,last,qm⟩
    · exact .inl done
    have dead : Dead u → Dead v := fun d => state.trans d
    rcases branch with stop | update | ⟨poll,live⟩
    · exact (stop.complete cut sim last on nv).prepend le (.refl _) dead qm writes
    · exact (update.advertise cut sim calls last on nv).prepend le (.refl _) dead qm writes
    · have next : Resume r k m t cfg root vs := by
        intro i x z' p' lt
        exact ih i (by omega)
      exact (poll.waitRead cut sim calls last on nv live next).prepend le (.refl _) dead qm writes

theorem Input.run (h : Input s (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : Calls env r k t cfg)
    (link : Linked r k n t cfg z s) (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    Result r k n t cfg z s s vs := by
  obtain ⟨w,a,x,head,call,path,_⟩ := h.first
  rcases link.walkQuiet cut sim path with done | ⟨j,nj,wait,qj⟩
  · exact .inl done
  rcases calls.clock call wait with done | ⟨l,b,v,jl,back,edge,reply,ql⟩
  · exact .inl done
  obtain ⟨u,init,d,loop,nu⟩ := h.loop head call edge reply link.reach net
  rcases back.walkQuiet cut sim init.after with done | ⟨m,lm,last,qm⟩
  · exact .inl done
  have same := SameTransport.above d (by decide)
  have depth := head.depth
  have w₁ : Output s s w := Writes.stack head.saves (by omega) (Nat.le_refl _)
  have w₂ : Output s w u := Writes.stack init.delta (by omega) (by omega)
  exact (loop.run cut sim calls last online nu).prepend (by omega) (.refl _)
    (fun old => (same.load Global.state 32 (by decide)).trans old) (qj.join (ql.join qm)) (w₁.join w₂)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
