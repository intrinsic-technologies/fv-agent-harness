import Harness.Proofs.ProcessTransportAppReadRegularSpec
import Harness.Proofs.ProcessTransportAppReadRegularClockSpec
import Harness.Proofs.ProcessTransportAppReadOnline
import Harness.Proofs.ProcessAppSendLow
import Harness.Proofs.Guarantees.TlsJournalTraceSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.PageTable Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

abbrev Throughout (r : KernelRun) (k i t : Nat) (Q : Nat → Prop) : Prop :=
  ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t Q

structure Replay (r : KernelRun) (k t : Nat) : Prop where
  run : ServiceTrace.Run r k t
  key : Main.bootKey r k ≠ none
  clock : RegularClock
  online : TlsTraceOnline

structure Visit (r : KernelRun) (k i t : Nat) (cfg : FilterConfig)
    (z : Socket) (peer : Peer) (s : Slot.CPU) : Prop where
  lo : k ≤ i
  hi : i ≤ t
  here : Boundary r i s
  reach : Reach cfg z
  online : z.phase = .online
  network : Recv.NetworkAt s cfg z peer

variable {r : KernelRun} {k i t m a b : Nat} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {s u x : Slot.CPU} {vs : List CoreTransfer.Word}

theorem Visit.keep (h : Visit r k i t cfg z peer s) (run : ServiceTrace.Run r k t)
    (lo : i ≤ m) (hi : m ≤ t) (here : Boundary r m u) (same : SameTransport s u) :
    Visit r k m t cfg z peer u := by
  have km := Nat.le_trans h.lo lo
  refine ⟨km,hi,here,h.reach,h.online,h.network.preserve h.reach same (.backed ?_)⟩
  have live := run.view.backed 0 m (by omega) (by omega) here.user
  intro addr valid
  have bytes := here.agree.bytes addr.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at bytes
  have phys : (Window.view Slot.home Slot.pages).vaToPa addr = some (Slot.phys addr) :=
    Window.translates.mpr ⟨valid,rfl⟩
  have ram := (mapped_read u.external phys).symm.trans bytes
  exact (congrArg Option.isSome ram).trans
    (live _ (userByteAddress_in_slot (here.mapped _ valid)))

private theorem unchangedLow (path : AppSend.Unchanged s u)
    (low : s.RIP.toNat < 0x100004c6e ∧ s.RIP ≠ pcAt 0x90) :
    u.RIP.toNat < 0x100004c6e ∧ u.RIP ≠ pcAt 0x90 := by
  induction path with
  | nil => exact low
  | cons _ _ target _ ih => exact ih ⟨target.2.2.2,target.1.2⟩

theorem Segment.low (path : Segment s u) (src : s.RIP.toNat < 0x100004c6e ∧ s.RIP ≠ pcAt 0x90) :
    u.RIP.toNat < 0x100004c6e ∧ u.RIP ≠ pcAt 0x90 := by
  induction path with
  | still _ p => exact unchangedLow p src
  | stack _ _ target _ _ => exact ⟨target.2.2.2,target.1.2⟩
  | join _ _ left right => exact right (left src)

theorem Segment.trace (path : Segment s u) (w : Replay r k t)
    (lo : k ≤ i) (hi : i ≤ t) (here : Boundary r i s)
    (src : s.RIP.toNat < 0x100004c6e ∧ s.RIP ≠ pcAt 0x90) :
    Throughout r k i t fun m => Boundary r m u ∧ CleanLow r i m := by
  induction path generalizing i with
  | still _ p => exact AppSend.lowPath w.run lo hi here src.1 src.2 p
  | stack edge _ target change room =>
    apply (AppSend.stepLow w.run lo hi here edge src.1 src.2 (.stack change (by omega)) target).bind
    rintro l _ lt _ ⟨_,last,clean⟩
    exact .inr ⟨l,Nat.le_refl _,lt,.empty,last,clean⟩
  | join first _ left right =>
    apply ServiceTrace.Through.bind (left lo hi here src)
    rintro l il lt _ ⟨next,pre⟩
    apply ServiceTrace.Through.bind (right (Nat.le_trans lo il) lt next (first.low src))
    rintro m _ mt _ ⟨last,post⟩
    exact .inr ⟨m,Nat.le_refl _,mt,.empty,last,pre.join post⟩

theorem Replay.walk (w : Replay r k t) (h : Visit r k i t cfg z peer s)
    (path : Segment s u) (src : s.RIP.toNat < 0x100004c6e ∧ s.RIP ≠ pcAt 0x90)
    (same : SameTransport s u) :
    Throughout r k i t fun m => Visit r k m t cfg z peer u ∧ CleanLow r i m := by
  apply ServiceTrace.Through.bind (path.trace w h.lo h.hi h.here src)
  rintro m le hi _ ⟨next,clean⟩
  exact .inr ⟨m,Nat.le_refl _,hi,.empty,h.keep w.run le hi next same,clean⟩

theorem Replay.timer (w : Replay r k t) (h : Visit r k i t cfg z peer s)
    (p : Point s a 6 vs) (push : Pushed s x 0x164 (pcAt b)) (edge : ServiceStep s x)
    (low : a < 0x4c6e ∧ b < 0x4c6e ∧ a ≠ 0x90 := by decide)
    (safe : SafeReturn (pcAt b) := by decide) (target : ProtectedOffset b := by decide) :
    Throughout r k i t fun m => ∃ u, Visit r k m t cfg z peer u ∧
      Point u b 6 vs ∧ Stable (physicalEnv r k t) s u ∧ CleanLow r i m := by
  have room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat := p.high
  apply (w.clock (d := 0) w.run h.lo h.hi h.here p.toFrame push edge room low safe target).bind
  rintro m le hi _ ⟨_,_,_,u,_,last,_,_,_,back,clean⟩
  have floor : globalEnd ≤ (stackPtr s).toNat - 48 := by have := p.high; omega
  have same := SameTransport.above back.delta (Nat.le_trans (by decide) floor)
  have delta := Delta.stack back.delta floor (Nat.le_refl _)
  exact .inr ⟨m,Nat.le_refl _,hi,.empty,u,h.keep w.run le hi last same,
    p.after delta back.frame.ready back.frame.rip back.sp,
    ⟨⟨⟨_,back.path⟩,back.sp,delta⟩,back.saved,flags_stack back.delta floor⟩,clean⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
