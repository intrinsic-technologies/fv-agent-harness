import Harness.Proofs.ProcessTransportPollTailSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Tail
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline (WireFromTls)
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
  ret : SendReturns r t
  frame : Launch.Machine.Frame root 0x75d (d+35) (pcAt j :: vs)
  limit : (pcAt j).toNat < 0x100100000
  safe : SafeReturn (pcAt j)

def Result (r : KernelRun) (k n t j : Nat) (root : Slot.CPU) (vs : List CoreTransfer.Word)
    (cfg : FilterConfig) (z₀ : Socket) : Prop :=
  WireFromTls r t ∨ ∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
    (z₀.phase = .online → Online root u j vs cfg z₀ z') ∧
    (z₀.phase = .sentSyn → j = 0x3b1 → Opening root u vs cfg z₀ z') ∧
    InsideBio r (k+n) (k+m)

variable {r : KernelRun} {k n t m d i j l : Nat} {s u root a y : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Result.before (le : n ≤ m) (first : InsideBio r (k+n) (k+m))
    (rest : Result r k m t j root vs cfg z₀) : Result r k n t j root vs cfg z₀ := by
  rcases rest with done | ⟨e,v,w,lt,h,onl,opn,last⟩
  · exact .inl done
  · exact .inr ⟨e,v,w,Nat.lt_of_le_of_lt le lt,h,onl,opn,first.join last⟩

theorem Context.follow (c : Context r k t d j root vs)
    (h : Linked r k n t cfg z s) (path : CertWalk s u)
    (next : ∀ {m}, Linked r k m t cfg z u → Result r k m t j root vs cfg z₀) :
    Result r k n t j root vs cfg z₀ := by
  rcases h.walkBio c.horizon c.run path with done | ⟨m,le,after,q⟩
  · exact .inl done
  · exact Result.before le q (next after)

theorem Context.clock (c : Context r k t d j root vs) (h : Linked r k n t cfg z s)
    (q : Point root s cfg z₀ z i (d+26) (pcAt j :: vs))
    (call : CertClockCall s y a l)
    (next : ∀ {m b}, Linked r k m t cfg z b →
      Point root b cfg z₀ z l (d+26) (pcAt j :: vs) → Result r k m t j root vs cfg z₀)
    (limit : (pcAt l).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt l) := by decide) :
    Result r k n t j root vs cfg z₀ := by
  refine c.follow h call.cert ?_
  intro m ha
  rcases ha.clockBio c.horizon c.view c.dispatch call with done |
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
    (c.follow hb back.cert (fun hv => next hv pt))

theorem Context.firstClock (c : Context r k t d j root vs) (h : Linked r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xacb (d+26) (pcAt j :: vs))
    (next : ∀ {m b}, Linked r k m t cfg z b →
      Point root b cfg z₀ z 0xad0 (d+26) (pcAt j :: vs) → Result r k m t j root vs cfg z₀) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨y,call⟩ := q.pos.call f.bank.room 0x164 0xad0 0xfffff694
    (pinnedacb f.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep q.pos (opacb f.wide) ⟨q.pos.ip,f.bank.room⟩
    (pinnedacb f.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,req⟩ := certClockCall (n := d+20) f call cert
  exact c.clock h q req next

theorem Context.secondClock (c : Context r k t d j root vs) (h : Linked r k n t cfg z s)
    (q : Point root s cfg z₀ z 0xb5f (d+26) (pcAt j :: vs))
    (next : ∀ {m b}, Linked r k m t cfg z b →
      Point root b cfg z₀ z 0xb64 (d+26) (pcAt j :: vs) → Result r k m t j root vs cfg z₀) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨y,call⟩ := q.pos.call f.bank.room 0x164 0xb64 0xfffff600
    (pinnedb5f f.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep q.pos (opb5f f.wide) ⟨q.pos.ip,f.bank.room⟩
    (pinnedb5f f.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨a,req⟩ := certClockCall (n := d+20) f call cert
  exact c.clock h q req next

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Tail
