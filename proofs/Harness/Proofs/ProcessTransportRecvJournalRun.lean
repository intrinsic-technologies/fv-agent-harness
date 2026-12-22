import Harness.Proofs.ProcessTransportRecvJournalTail

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {r : KernelRun} {start k n t : Nat} {cfg : FilterConfig}
    {s u a b root : Slot.CPU} {z z' : Socket} {p : Peer} {vs : List Word}

def JournalResume (start : Nat) (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (root : Slot.CPU)
    (vs : List Word) : Prop :=
  ∀ {m : Nat} {u : Slot.CPU} {z : Socket} {q : Peer}, n < m →
    JournalLinked start r k m t cfg z u → z.phase = .online → NetworkAt u cfg z q →
    Loop root u 0xe06 (pcAt 0x16e4 :: vs) → JournalResult start r k m t cfg z root u vs

theorem Loop.journalAgain (h : Loop root s 0xe39 (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : JournalCallees r k t cfg)
    (link : JournalLinked start r k n t cfg z s) (online : z.phase = .online) (net : NetworkAt s cfg z p)
    (next : JournalResume start r k n t cfg root vs) : JournalResult start r k n t cfg z root s vs := by
  obtain ⟨a,x,call⟩ := h.timer
  rcases link.walkQuiet cut sim call.cert (by rw [call.request.pos.ip]; decide) with done | ⟨j,nj,wait,qj⟩
  · exact .inl done
  rcases wait.clockQuiet cut calls.view (cut.dispatches calls.view) call with done | ⟨l,b,v,jl,back,edge,reply,ql⟩
  · exact .inl done
  obtain ⟨u,path,net',state,_,writes,branch⟩ := h.tick link.reach net call edge reply
  have safe : JournalTarget u.RIP := by
    rcases branch with ⟨again,_⟩ | ⟨stop,_⟩
    · rw [again.frame.rip]; decide
    · rw [stop.frame.rip]; decide
  rcases back.walkQuiet cut sim path safe with done | ⟨m,lm,last,qm⟩
  · exact .inl done
  have dead : Dead s → Dead u := fun d => state.trans d
  rcases branch with ⟨restart,_⟩ | ⟨stop,_⟩
  · exact (next (by omega) last online net' restart).prepend (by omega) (.refl _) dead (qj.join (ql.join qm)) writes
  · exact (stop.tail.journalComplete cut sim last online net').prepend (by omega) (.refl _) dead (qj.join (ql.join qm)) writes

theorem Loop.journalWaitRead (h : Loop root s 0xe2c (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : JournalCallees r k t cfg)
    (link : JournalLinked start r k n t cfg z s) (online : z.phase = .online) (net : NetworkAt s cfg z p)
    (live : ¬ Dead s) (next : JournalResume start r k n t cfg root vs) :
    JournalResult start r k n t cfg z root s vs := by
  obtain ⟨a,call,na⟩ := h.poll link.reach net
  rcases link.walkQuiet cut sim call.path (by rw [call.frame.rip]; decide) with done | ⟨j,nj,atPoll,qj⟩
  · exact .inl done
  rcases calls.poll (d := 0) atPoll call.frame na.access na.route na.sock na.peer online
      (by decide) (by decide) (by decide) with done | ⟨l,b,y,jl,back,ret,ql⟩
  · exact .inl done
  obtain ⟨q,peer⟩ := ret.peer
  have nb : NetworkAt b cfg y q := ⟨ret.socket,peer,ret.route,ret.access⟩
  obtain ⟨pos,_,_⟩ := h.polled call ret.frame ret.sp ret.saved ret.writes.change
  obtain ⟨u,path,mem,_,branch⟩ := pos.polledBranch
  have safe : JournalTarget u.RIP := by
    rcases branch with stop | sample
    · rw [stop.frame.rip]; decide
    · rw [sample.frame.rip]; decide
  rcases back.walkQuiet cut sim path safe with done | ⟨m,lm,last,qm⟩
  · exact .inl done
  have nu := nb.same back.reach mem
  have dead : Dead s → Dead u := fun d => False.elim (live d)
  have dep := h.depth
  have size := call.depth
  have w₁ : Output root s a := Writes.stack call.delta (by omega) (by omega)
  have w₂ : Output root a b := Writes.callee ret.writes.change ret.writes.gap ret.writes.guard (by omega) (by omega)
  have writes := w₁.join (w₂.join (Writes.same mem))
  rcases branch with stop | sample
  · exact (stop.tail.journalComplete cut sim last ret.online nu).prepend (by omega) ret.same dead (qj.join (ql.join qm)) writes
  · have later : JournalResume start r k m t cfg root vs := by
      intro i w z' p' mi
      exact next (by omega)
    exact (sample.journalAgain cut sim calls last ret.online nu later).prepend (by omega) ret.same dead (qj.join (ql.join qm)) writes

theorem Loop.journalRun (h : Loop root s 0xe06 (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : JournalCallees r k t cfg)
    (link : JournalLinked start r k n t cfg z s) (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    JournalResult start r k n t cfg z root s vs := by
  suffices go : ∀ fuel j, t < k+j+fuel → ∀ {u : Slot.CPU} {y : Socket} {q : Peer},
      JournalLinked start r k j t cfg y u → y.phase = .online → NetworkAt u cfg y q →
      Loop root u 0xe06 (pcAt 0x16e4 :: vs) → JournalResult start r k j t cfg y root u vs from
    go (t+1) n (by omega) link online net h
  intro fuel
  induction fuel with
  | zero =>
    intro j bound u y q here
    have := here.bound
    omega
  | succ fuel ih =>
    intro j bound u y q here on nu head
    obtain ⟨v,peer,w,nv,state,writes,branch⟩ := head.step here.reach nu
    have safe : JournalTarget v.RIP := by
      rcases branch with stop | update | ⟨poll,_⟩
      · rw [stop.frame.rip]; decide
      · rw [update.frame.rip]; decide
      · rw [poll.frame.rip]; decide
    rcases here.walkQuiet cut sim w safe with done | ⟨m,le,last,qm⟩
    · exact .inl done
    have dead : Dead u → Dead v := fun d => state.trans d
    rcases branch with stop | update | ⟨poll,live⟩
    · exact (stop.journalComplete cut sim last on nv).prepend le (.refl _) dead qm writes
    · exact (update.journalAdvertise cut sim calls last on nv).prepend le (.refl _) dead qm writes
    · have next : JournalResume start r k m t cfg root vs := by
        intro i x z' p' lt
        exact ih i (by omega)
      exact (poll.journalWaitRead cut sim calls last on nv live next).prepend le (.refl _) dead qm writes

theorem Input.journalRun (h : Input s (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : JournalCallees r k t cfg)
    (link : JournalLinked start r k n t cfg z s) (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    JournalResult start r k n t cfg z s s vs := by
  obtain ⟨w,a,x,head,call,path,_⟩ := h.first
  rcases link.walkQuiet cut sim path (by rw [call.request.pos.ip]; decide) with done | ⟨j,nj,wait,qj⟩
  · exact .inl done
  rcases wait.clockQuiet cut calls.view (cut.dispatches calls.view) call with done | ⟨l,b,v,jl,back,edge,reply,ql⟩
  · exact .inl done
  obtain ⟨u,init,d,loop,nu⟩ := h.loop head call edge reply link.reach net
  rcases back.walkQuiet cut sim init.after (by rw [loop.frame.rip]; decide) with done | ⟨m,lm,last,qm⟩
  · exact .inl done
  have same := SameTransport.above d (by decide)
  have depth := head.depth
  have w₁ : Output s s w := Writes.stack head.saves (by omega) (Nat.le_refl _)
  have w₂ : Output s w u := Writes.stack init.delta (by omega) (by omega)
  exact (loop.journalRun cut sim calls last online nu).prepend (by omega) (.refl _)
    (fun old => (same.load Global.state 32 (by decide)).trans old) (qj.join (ql.join qm)) (w₁.join w₂)

theorem journalReceive (send : JournalSendSegment)
    (poll : ∀ {r : KernelRun} {k t : Nat} {cfg : FilterConfig},
      Horizon r k t → ViewAt r k t → ExecutesForms r t → Poll.JournalOnlineCall r k t cfg) :
    JournalReceive := by
  intro start r k n t cfg s z p vs input cut view forms link online net
  rcases input.journalRun cut (cut.simulates view forms) ⟨view,poll cut view forms,send⟩
      link online net with done | ⟨m,u,y,le,last,ret,rest⟩
  · exact .inl done
  refine .inr ⟨m,u,y,?_,last,ret,rest⟩
  apply Nat.lt_of_le_of_ne le
  intro eq
  subst m
  have same := link.agree.regs.rip.trans last.agree.regs.rip.symm
  rw [input.frame.rip,ret.frame.rip] at same
  exact (by decide : pcAt 0xddc ≠ pcAt 0x16e4) same

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
