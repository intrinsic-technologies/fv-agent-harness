import Harness.Proofs.Guarantees.SegmentAdvance
import Harness.Proofs.Guarantees.SegmentCallback
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessTransportCursorSession
import Harness.Proofs.ProcessTransportReadDeltaFrame

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open Kernel.Spec.Machine (stackPtr stackTop)
open Kernel.Spec.PacketFilter (FilterConfig)
open JobChannel.Startup (Mapped)
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open _root_.Harness.Proofs.ServiceObservable (TlsPending)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open ServiceTrace (During Through)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

private def inside (r : KernelRun) (x : Nat) : Prop :=
  serviceUser r x = true → CallbackSite (slotCpu r x).RIP

private theorem stillPending {r : KernelRun} {i l : Nat}
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (sites : During (inside r) (i+1) (l+1)) : TlsPending r i l := by
  intro x ix xl user ret
  have pc : CallbackSite (slotCpu r x).RIP := sites x ix (Nat.lt_succ_of_le xl) user
  exact outer (ret.1 ▸ pc)

private theorem resumed {r : KernelRun} {k i l : Nat} {f : SecureForeign} {w : Slot.CPU}
    (initial : InLibrary r k i (i+1) f)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (il : i < l) (sites : During (inside r) (i+1) l)
    (last : Boundary r l w) (code : mbedCode w.RIP) : InLibrary r k i l f := by
  have high : mbedCode (r.state l).cpu.RIP := last.agree.regs.rip ▸ code
  refine ⟨initial.first,initial.key,initial.lo,il,initial.entry,initial.caller,
    initial.args,stillPending (l := l) outer ?_,high,initial.returnSite⟩
  intro x lo hi user
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact sites x lo lt user
  · exact librarySite high

private def returned (r : KernelRun) (i : Nat) (cfg : FilterConfig)
    (z : Socket) (f : SecureForeign) (s : Slot.CPU) (m : Nat) : Prop :=
  ∃ y q u, i+1 < m ∧ Boundary r m u ∧ Reach cfg y ∧ y.phase = .online ∧
    Recv.NetworkAt u cfg y q ∧ y.prior = z.prior ∧ LibraryReturn f s u ∧
    TlsPending r i (m-1) ∧ mbedReturn (slotCpu r (i+1)) (slotCpu r m) ∧
    (∀ x, i < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)

theorem online : TlsTraceOnline := by
  intro r k t i cfg z peer s f run it start reach initial outer phase net image _
  have ki := initial.lo
  suffices go : ∀ fuel a, ∀ (v : Slot.CPU) (y : Socket) (q : Peer),
      i < a → a ≤ t → t < a + fuel →
      Boundary r a v → InLibrary r k i a f →
      Reach cfg y → y.phase = .online → Recv.NetworkAt v cfg y q → y.prior = z.prior →
      LibraryChanges f s v (stackPtr (slotCpu r (i+1))).toNat →
      During (Regular r k t) (i+1) a → During (inside r) (i+1) a →
      Through (Regular r k t) (fun j => ¬ AtCall r j) (i+1) t (returned r i cfg z f s) from
    go t (i+1) s z peer (by omega) it (by omega) start initial reach phase net rfl
      (.refl _ _ _) .empty .empty
  intro fuel
  induction fuel with
  | zero =>
    intro a v y q _ atCut bound
    exact (Nat.not_lt_of_ge atCut bound).elim
  | succ fuel ih =>
    intro a v y q ia atCut bound before live socket onLine current prior acc prev sites
    rcases advance run atCut before live outer with
      ⟨steps,stop⟩ | ⟨m,_,mt,steps,u,am,dest,ready,same,delta,region,out⟩
    · exact .inl ⟨prev.join steps,stop⟩
    have seen : During (inside r) (i+1) m := sites.join region
    have path := prev.join steps
    have full := acc.join delta
    have atDest := current.preserve socket same (current.access.keep delta.read.change)
    rcases out with ⟨_,hit,args⟩ | ⟨back,result⟩
    · have mapped : Mapped ServiceElf.image u :=
        full.read.change.mapped image (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)
      have site : Http.Cpu.At u 0x1630 ∨ Http.Cpu.At u 0x1685 := by
        rcases hit with send | recv
        · exact .inl ⟨mapped,ready,by decide,send⟩
        · exact .inr ⟨mapped,ready,by decide,recv⟩
      rcases callback (i := i) (f := f) run (by omega) mt dest socket onLine atDest site args with
        ⟨walk,cut⟩ | ⟨l,ml,lt,walk,x,p,w,last,next,phase',access,stable,changes,code⟩
      · exact .inl ⟨path.join (fun j lo hi => (walk j lo hi).1),cut.quiet⟩
      have body : During (inside r) (i+1) l :=
        seen.join (fun j lo hi => (walk j lo hi).region)
      exact ih l w x p (by omega) lt (by omega) last
        (resumed initial outer (by omega) body last code) next phase' access
        (stable.trans prior) (full.join changes) (path.join (fun j lo hi => (walk j lo hi).1)) body
    · have frame := InvocationFrame.ofChanges (i := i) start dest full ready back result
      have pending : TlsPending r i (m-1) := by
        apply stillPending outer
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        exact seen
      exact .inr ⟨m,by omega,mt,path,y,q,u,by omega,dest,socket,onLine,atDest,prior,
        frame.returned start dest,pending,back,fun x ix xm => seen x ix xm⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
