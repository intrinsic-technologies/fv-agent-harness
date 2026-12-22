import Harness.Proofs.ProcessTransportPollTraceAboveSpec
import Harness.Proofs.ProcessTransportSendTraceSpec
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessScrubStackHelper
import Harness.Proofs.ProcessScrubQuiet
import Harness.Proofs.ProcessServiceCallsStack
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.HighMainBootProtectReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.TraceTail
attribute [local instance] SiteScope.noFill

open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut helperCleanStackThrough certQuiet)
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
open ServiceElf.Ops Http.Cpu

structure Context (r : KernelRun) (k t d j : Nat) (root : Slot.CPU)
    (vs : List CoreTransfer.Word) : Prop where
  run : ServiceTrace.Run r k t
  active : TracePushOnline
  idle : TracePushIdle
  frame : Launch.Machine.Frame root 0x75d (d+35) (pcAt j :: vs)
  limit : (pcAt j).toNat < 0x100004c6e
  safe : SafeReturn (pcAt j)
  target : ProtectedOffset j
  room : Launch.Machine.srcEnd + 280 ≤ (stackPtr root).toNat

structure Tick (r : KernelRun) (k n t : Nat) (s : Slot.CPU) : Prop where
  lo : k ≤ n
  hi : n ≤ t
  here : Boundary r n s

abbrev Result (r : KernelRun) (k n t j : Nat) (root : Slot.CPU) (vs : List CoreTransfer.Word)
    (cfg : FilterConfig) (z₀ : Socket) : Prop :=
  ServiceTrace.Through (HelperStep r k t) (HelperCut r) n t fun l =>
    n < l ∧ ∃ u z', Boundary r l u ∧ Reach cfg z' ∧
      (z₀.phase = .online → Online root u j vs cfg z₀ z') ∧
      (z₀.phase = .sentSyn → j = 0x3b1 → Opening root u vs cfg z₀ z') ∧
      CleanLow r n l ∧ LibFoot.Above r n l (stackPtr root).toNat

variable {r : KernelRun} {k n t m d i j l : Nat} {s u root y : Slot.CPU}
    {cfg : FilterConfig} {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Result.before (le : n ≤ m) (first : ServiceTrace.During (HelperStep r k t) n m)
    (clean : CleanLow r n m) (above : LibFoot.Above r n m (stackPtr root).toNat)
    (rest : Result r k m t j root vs cfg z₀) : Result r k n t j root vs cfg z₀ := by
  rcases rest with ⟨steps,cut⟩ | ⟨e,me,et,steps,lt,u,z',last,reach,live,opening,suffix,kept⟩
  · exact .inl ⟨first.join steps,cut⟩
  · exact .inr ⟨e,Nat.le_trans le me,et,first.join steps,Nat.lt_of_le_of_lt le lt,
      u,z',last,reach,live,opening,clean.join suffix,above.join kept⟩

theorem Context.follow (c : Context r k t d j root vs) (h : Tick r k n t s)
    (path : CleanProtectedWalk s u) (stable : StableWalk (stackPtr root).toNat s u)
    (away : s.RIP ≠ pcAt 0x1a82)
    (last : u.RIP.toNat < 0x100004c6e)
    (next : ∀ {m}, Tick r k m t u → Result r k m t j root vs cfg z₀) :
    Result r k n t j root vs cfg z₀ := by
  rcases helperCleanStackThrough ServiceTrace.advanceThrough certQuiet
      c.run.horizon c.run.view c.run.forms path stable away h.lo h.hi h.here
      (fun {_} dest => TlsEntrySp.Observation.low dest last) with cut |
      ⟨m,le,mt,steps,after,clean,above⟩
  · exact .inl cut
  · exact Result.before le steps clean above (next ⟨Nat.le_trans h.lo le,mt,after⟩)

theorem Context.clock (c : Context r k t d j root vs) (h : Tick r k n t s)
    (q : Point root s cfg z₀ z i (d+26) (pcAt j :: vs))
    (call : Binary.Pushed s y 0x164 (pcAt l)) (cert : CertStep (zone := SiteScope.noFill) s y)
    (next : ∀ {m b}, Tick r k m t b →
      Point root b cfg z₀ z l (d+26) (pcAt j :: vs) → Result r k m t j root vs cfg z₀)
    (away : pcAt i ≠ pcAt 0x1a82 := by decide)
    (limit : (pcAt l).toNat < 0x100004c6e := by decide)
    (safe : SafeReturn (pcAt l) := by decide)
    (target : ProtectedOffset l := by decide) : Result r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  have depth := q.here.depth
  have high := c.room
  have space : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat := by omega
  have top : (stackPtr s).toNat ≤ (stackPtr root).toNat := by omega
  obtain ⟨a,req,path,stable⟩ := HighMain.BootTime.callTyped (zone := SiteScope.noFill)
    (n := d+20) f call cert space
  refine c.follow h path (stable.mono top) (by rw [q.pos.ip]; exact away)
    (by rw [req.request.pos.ip]; decide) ?_
  intro m ha
  rcases ServiceTrace.helperClockStack (zone := SiteScope.noFill) c.run req space
      ha.lo ha.hi ha.here with cut | ⟨e,me,et,steps,_,b,value,atReply,sys,reply,site,above⟩
  · exact .inl cut
  have issued : CleanLow r m e := by
    intro x mx xe user
    rw [site x mx xe user]
    decide
  obtain ⟨v,back,rest,kept⟩ := HighMain.BootTime.backTyped (zone := SiteScope.noFill)
    (env := physicalEnv r k t) req f sys reply (Nat.lt_trans limit (by decide)) safe target
  have pos : At v l := ⟨back.frame.mapped,back.frame.ready,back.frame.wide,back.frame.rip⟩
  have room := req.room
  have pt : Point root v cfg z₀ z l (d+26) (pcAt j :: vs) :=
    ⟨q.toSnapshot.stack back.delta room,q.here.afterCall pos back.sp back.saved back.delta,
      q.writes.join (.stack back.delta room (by omega) (by omega)),q.same,q.online,
      fun dead => Dead.keep (q.dead dead) back.delta (.inl (Nat.le_trans (by decide) room))⟩
  have hb : Tick r k e t b := ⟨Nat.le_trans ha.lo me,et,atReply⟩
  exact Result.before me steps issued (above.mono top)
    (c.follow hb rest (kept.mono top) (by rw [reply.ip]; decide)
      (by rw [pos.ip]; exact limit) (fun hv => next hv pt))

theorem Context.firstClock (c : Context r k t d j root vs) (h : Tick r k n t s)
    (q : Point root s cfg z₀ z 0xacb (d+26) (pcAt j :: vs))
    (next : ∀ {m b}, Tick r k m t b →
      Point root b cfg z₀ z 0xad0 (d+26) (pcAt j :: vs) → Result r k m t j root vs cfg z₀) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨y,call⟩ := q.pos.call f.bank.room 0x164 0xad0 0xfffff694
    (pinnedacb f.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep (zone := SiteScope.noFill) q.pos (opacb f.wide) ⟨q.pos.ip,f.bank.room⟩
    (pinnedacb f.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact c.clock h q call cert next

theorem Context.secondClock (c : Context r k t d j root vs) (h : Tick r k n t s)
    (q : Point root s cfg z₀ z 0xb5f (d+26) (pcAt j :: vs))
    (next : ∀ {m b}, Tick r k m t b →
      Point root b cfg z₀ z 0xb64 (d+26) (pcAt j :: vs) → Result r k m t j root vs cfg z₀) :
    Result r k n t j root vs cfg z₀ := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨y,call⟩ := q.pos.call f.bank.room 0x164 0xb64 0xfffff600
    (pinnedb5f f.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep (zone := SiteScope.noFill) q.pos (opb5f f.wide) ⟨q.pos.ip,f.bank.room⟩
    (pinnedb5f f.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact c.clock h q call cert next

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.TraceTail
