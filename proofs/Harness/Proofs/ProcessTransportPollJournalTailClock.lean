import Harness.Proofs.ProcessTransportPollJournalTailSpec
import Harness.Proofs.ProcessTransportPollJournalTargets
import Harness.Proofs.ProcessTransportCursorJournalClock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.JournalTail
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
open ServiceElf.Ops Http.Cpu

structure Context (r : KernelRun) (k t d j : Nat) (root : Slot.CPU)
    (vs : List CoreTransfer.Word) : Prop where
  horizon : Horizon r k t
  run : Simulates r k t
  view : ViewAt r k t
  dispatch : Dispatches r k t
  frame : Launch.Machine.Frame root 0x75d (d+35) (pcAt j :: vs)
  limit : (pcAt j).toNat < 0x100100000
  safe : SafeReturn (pcAt j)
  target : JournalTarget (pcAt j)

def Result (origin : Nat) (r : KernelRun) (k n t j : Nat) (root : Slot.CPU) (vs : List CoreTransfer.Word)
    (cfg : FilterConfig) (z₀ : Socket) : Prop :=
  JournalCut r origin t ∨ ∃ m u z', n < m ∧ JournalLinked origin r k m t cfg z' u ∧
    (z₀.phase = .online → Online root u j vs cfg z₀ z') ∧
    (z₀.phase = .sentSyn → j = 0x3b1 → Opening root u vs cfg z₀ z') ∧
    NoSend r (k+n) (k+m)

variable {r : KernelRun} {origin k n t m d i j l : Nat} {s u root a y : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Result.before (le : n ≤ m) (first : NoSend r (k+n) (k+m))
    (rest : Result origin r k m t j root vs cfg z₀) : Result origin r k n t j root vs cfg z₀ := by
  rcases rest with done | ⟨e,v,w,lt,h,onl,opn,last⟩
  · exact .inl done
  · exact .inr ⟨e,v,w,Nat.lt_of_le_of_lt le lt,h,onl,opn,first.join last⟩

theorem Context.follow (c : Context r k t d j root vs)
    (h : JournalLinked origin r k n t cfg z s) (path : CertWalk s u) (target : JournalTarget u.RIP)
    (next : ∀ {m}, JournalLinked origin r k m t cfg z u → Result origin r k m t j root vs cfg z₀) :
    Result origin r k n t j root vs cfg z₀ := by
  rcases h.walkQuiet c.horizon c.run path target with done | ⟨m,le,after,q⟩
  · exact .inl done
  · exact Result.before le q (next after)

theorem Context.clock (c : Context r k t d j root vs) (h : JournalLinked origin r k n t cfg z s)
    (q : Point root s cfg z₀ z i (d+26) (pcAt j :: vs))
    (call : CertClockCall s y a l)
    (next : ∀ {m b}, JournalLinked origin r k m t cfg z b →
      Point root b cfg z₀ z l (d+26) (pcAt j :: vs) → Result origin r k m t j root vs cfg z₀)
    (limit : (pcAt l).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt l) := by decide)
    (target : JournalTarget (pcAt l) := by decide) :
    Result origin r k n t j root vs cfg z₀ := by
  refine c.follow h call.cert (by rw [call.request.pos.ip]; decide) ?_
  intro m ha
  rcases ha.clockQuiet c.horizon c.view c.dispatch call with done |
      ⟨e,b,value,lt,hb,sys,reply,quiet⟩
  · exact .inl done
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨v,back⟩ := call.resume f sys reply limit safe
  have pos : At v l := ⟨back.frame.mapped,back.frame.ready,back.frame.wide,back.frame.rip⟩
  have depth := q.here.depth
  have room := call.room
  have pt : Point root v cfg z₀ z l (d+26) (pcAt j :: vs) :=
    ⟨q.toSnapshot.stack back.delta room,q.here.afterCall pos back.sp back.saved back.delta,
      q.writes.join (.stack back.delta room (by omega) (by omega)),q.same,q.online,
      fun dead => Dead.keep (q.dead dead) back.delta (.inl (Nat.le_trans (by decide) room))⟩
  exact Result.before (Nat.le_of_lt lt) quiet
    (c.follow hb back.cert (pt.journalTarget target) (fun hv => next hv pt))

theorem Context.firstClock (c : Context r k t d j root vs) (h : JournalLinked origin r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xacb (d+26) (pcAt j :: vs))
    (next : ∀ {m b}, JournalLinked origin r k m t cfg z b →
      Point root b cfg z₀ z 0xad0 (d+26) (pcAt j :: vs) → Result origin r k m t j root vs cfg z₀) :
    Result origin r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨y,call⟩ := q.pos.call f.bank.room 0x164 0xad0 0xfffff694
    (pinnedacb f.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep q.pos (opacb f.wide) ⟨q.pos.ip,f.bank.room⟩
    (pinnedacb f.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,req⟩ := certClockCall (n := d+20) f call cert
  exact c.clock h q req next

theorem Context.secondClock (c : Context r k t d j root vs) (h : JournalLinked origin r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xb5f (d+26) (pcAt j :: vs))
    (next : ∀ {m b}, JournalLinked origin r k m t cfg z b →
      Point root b cfg z₀ z 0xb64 (d+26) (pcAt j :: vs) → Result origin r k m t j root vs cfg z₀) :
    Result origin r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨y,call⟩ := q.pos.call f.bank.room 0x164 0xb64 0xfffff600
    (pinnedb5f f.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep q.pos (opb5f f.wide) ⟨q.pos.ip,f.bank.room⟩
    (pinnedb5f f.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,req⟩ := certClockCall (n := d+20) f call cert
  exact c.clock h q req next

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.JournalTail
