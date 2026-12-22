import Harness.Proofs.ProcessTransportRecvFinish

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

def Resume (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (root : Slot.CPU)
    (vs : List Word) : Prop :=
  ∀ {m : Nat} {u : Slot.CPU} {z : Socket} {q : Peer}, n < m →
    Linked r k m t cfg z u → z.phase = .online → NetworkAt u cfg z q →
    Loop root u 0xe06 (pcAt 0x16e4 :: vs) → Result r k m t cfg z root u vs

theorem Loop.again (h : Loop root s 0xe39 (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : Calls env r k t cfg)
    (link : Linked r k n t cfg z s) (online : z.phase = .online) (net : NetworkAt s cfg z p)
    (next : Resume r k n t cfg root vs) : Result r k n t cfg z root s vs := by
  obtain ⟨a,x,call⟩ := h.timer
  rcases link.walkQuiet cut sim call.cert with done | ⟨j,nj,wait,qj⟩
  · exact .inl done
  rcases calls.clock call wait with done | ⟨l,b,v,jl,back,edge,reply,ql⟩
  · exact .inl done
  obtain ⟨u,path,net',state,_,writes,branch⟩ := h.tick link.reach net call edge reply
  rcases back.walkQuiet cut sim path with done | ⟨m,lm,last,qm⟩
  · exact .inl done
  have dead : Dead s → Dead u := fun d => state.trans d
  rcases branch with ⟨restart,_⟩ | ⟨stop,_⟩
  · exact (next (by omega) last online net' restart).prepend (by omega) (.refl _) dead (qj.join (ql.join qm)) writes
  · exact (stop.tail.complete cut sim last online net').prepend (by omega) (.refl _) dead (qj.join (ql.join qm)) writes

theorem Loop.waitRead (h : Loop root s 0xe2c (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : Calls env r k t cfg)
    (link : Linked r k n t cfg z s) (online : z.phase = .online) (net : NetworkAt s cfg z p)
    (live : ¬ Dead s) (next : Resume r k n t cfg root vs) :
    Result r k n t cfg z root s vs := by
  obtain ⟨a,call,na⟩ := h.poll link.reach net
  rcases link.walkQuiet cut sim call.path with done | ⟨j,nj,atPoll,qj⟩
  · exact .inl done
  have alive : ¬ Dead a := by
    have low := call.frame.bank.free.low
    have size := call.depth
    have same := SameTransport.above call.delta (Nat.le_trans (by decide : _ ≤ floor) (by omega))
    exact fun d => live ((same.load Global.state 32 (by decide)).symm.trans d)
  rcases calls.poll atPoll call.frame na online alive with done | ⟨l,b,y,jl,back,ret,ql⟩
  · exact .inl done
  obtain ⟨q,peer⟩ := ret.peer
  have nb : NetworkAt b cfg y q := ⟨ret.socket,peer,ret.route,ret.access⟩
  obtain ⟨pos,_,_⟩ := h.polled call ret.frame ret.sp ret.saved ret.writes.change
  obtain ⟨u,path,mem,_,branch⟩ := pos.polledBranch
  rcases back.walkQuiet cut sim path with done | ⟨m,lm,last,qm⟩
  · exact .inl done
  have nu := nb.same back.reach mem
  have dead : Dead s → Dead u := fun d => False.elim (live d)
  have dep := h.depth
  have size := call.depth
  have w₁ : Output root s a := Writes.stack call.delta (by omega) (by omega)
  have w₂ : Output root a b := Writes.callee ret.writes.change ret.writes.gap ret.writes.guard (by omega) (by omega)
  have writes := w₁.join (w₂.join (Writes.same mem))
  rcases branch with stop | sample
  · exact (stop.tail.complete cut sim last ret.online nu).prepend (by omega) ret.same dead (qj.join (ql.join qm)) writes
  · have later : Resume r k m t cfg root vs := by
      intro i w z' p' mi
      exact next (by omega)
    exact (sample.again cut sim calls last ret.online nu later).prepend (by omega) ret.same dead (qj.join (ql.join qm)) writes

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
