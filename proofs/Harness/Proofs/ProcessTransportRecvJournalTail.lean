import Harness.Proofs.ProcessTransportRecvJournalSpec
import Harness.Proofs.ProcessTransportRecvUpdate
import Harness.Proofs.ProcessTransportCursorJournalClock
import Harness.Proofs.ProcessTransportPollJournalInterface
import Harness.Proofs.ProcessTransportJournalSendSpec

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

structure JournalCallees (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : Prop where
  view : ViewAt r k t
  poll : Poll.JournalOnlineCall r k t cfg
  send : JournalSendSegment

def JournalResult (start : Nat) (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (z : Socket) (root s : Slot.CPU) (vs : List Word) : Prop :=
  JournalCut r start t ∨ ∃ m u z', n ≤ m ∧ JournalLinked start r k m t cfg z' u ∧
    Returned root u vs cfg z z' ∧ (Dead s → Dead u) ∧ NoSend r (k+n) (k+m) ∧ Output root s u

theorem JournalResult.prepend {m : Nat} (h : JournalResult start r k m t cfg z' root u vs)
    (le : n ≤ m) (same : Poll.Preserved z z') (dead : Dead s → Dead u)
    (quiet : NoSend r (k+n) (k+m)) (writes : Output root s u) :
    JournalResult start r k n t cfg z root s vs := by
  rcases h with done | ⟨l,w,y,ml,link,ret,hdead,rest,full⟩
  · exact .inl done
  · exact .inr ⟨l,w,y,Nat.le_trans le ml,link,⟨ret.frame,ret.sp,ret.saved,
      same.trans ret.same,ret.online,ret.access⟩,fun d => hdead (dead d),quiet.join rest,writes.join full⟩

variable {depth : Nat}

theorem Tail.journalComplete (h : Tail root s 0xeda depth (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t)
    (link : JournalLinked start r k n t cfg z s)
    (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    JournalResult start r k n t cfg z root s vs := by
  obtain ⟨u,path,f,sp,mem,_,saved⟩ := h.returned
  rcases link.walkQuiet cut sim path (by rw [f.rip]; decide) with done | ⟨m,le,next,quiet⟩
  · exact .inl done
  · exact .inr ⟨m,u,z,le,next,⟨f,sp,saved,.refl _,online,⟨p,net.same link.reach mem⟩⟩,
      fun d => by unfold Dead; rw [mem]; exact d,quiet,Writes.same mem⟩

theorem Tail.journalAdvertise (h : Tail root s 0xec2 36 (pcAt 0x16e4 :: vs))
    (cut : Horizon r k t) (sim : Simulates r k t) (calls : JournalCallees r k t cfg)
    (link : JournalLinked start r k n t cfg z s) (online : z.phase = .online)
    (net : NetworkAt s cfg z p) : JournalResult start r k n t cfg z root s vs := by
  obtain ⟨a,call,args,stamp,na,_,state⟩ := h.update link.reach online net
  rcases link.walkQuiet cut sim call.path (by rw [call.frame.rip]; decide) with done | ⟨j,nj,atSend,qj⟩
  · exact .inl done
  rcases calls.send (d := 16) atSend cut sim calls.view (cut.dispatches calls.view)
      call.frame na.access na.route stamp args (Segment.update online p.rcvNxt p.window)
      (by decide) (by decide) (by decide) with done | ⟨l,u,ok,jl,atRet,ql,result⟩
  · exact .inl done
  have ret := Updated.ofSend result atSend.reach na online
  obtain ⟨same,on⟩ := ret.socket online
  obtain ⟨q,nu⟩ := ret.access
  obtain ⟨v,path,mem,tail,_⟩ := h.updated call ret.frame ret.sp ret.saved
  rcases atRet.walkQuiet cut sim path (by rw [tail.frame.rip]; decide) with done | ⟨m,lm,atExit,qm⟩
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
  exact (tail.journalComplete cut sim atExit on (nu.same atRet.reach mem)).prepend
    (by omega) same dead (qj.join (ql.join qm)) (w₁.join (w₂.join (.same mem)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
