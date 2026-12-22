import Harness.Proofs.ProcessTransportAppFinishPrivate
import Harness.Proofs.ProcessTransportAppFinishEdge
import Harness.Proofs.ProcessAppSendLow
import Harness.Proofs.ProcessTransportActiveSetup

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

open ServiceTrace (Through During)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {root : Nat}

abbrev Stopped (r : KernelRun) (k root t : Nat) : Prop :=
  During (Regular r k t) root t ∧ ¬ AtCall r t

structure Prefix (r : KernelRun) (k root t n : Nat) : Prop where
  lo : k ≤ n
  fromRoot : root ≤ n
  hi : n ≤ t
  regular : During (Regular r k t) root n

structure Visit (r : KernelRun) (k root t n : Nat) (z : Socket) (s : Slot.CPU) : Prop
    extends Prefix r k root t n where
  here : Boundary r n s
  reach : Reach (AppWalk.config r k) z

structure Active (r : KernelRun) (k root t n : Nat) (z : Socket) (s : Slot.CPU) : Prop where
  visit : Visit r k root t n z s
  online : z.phase = .online
  setup : ActiveSetup r k n
  peer : ∃ q, Recv.NetworkAt s (AppWalk.config r k) z q

theorem Prefix.append (pre : Prefix r k root t n) (suffix : During (Regular r k t) n m) :
    During (Regular r k t) root m := by
  intro j lo hi
  exact (Nat.lt_or_ge j n).elim (pre.regular j lo) (fun ge => suffix j ge hi)

theorem Prefix.follow {Q : Nat → Prop} (pre : Prefix r k root t n)
    (next : Through (Regular r k t) (fun i => ¬ AtCall r i) n t Q) :
    Stopped r k root t ∨ ∃ m, n ≤ m ∧ Prefix r k root t m ∧ Q m := by
  rcases next with ⟨tail,cut⟩ | ⟨m,le,hi,tail,q⟩
  · exact .inl ⟨pre.append tail,cut⟩
  exact .inr ⟨m,le,⟨Nat.le_trans pre.lo le,Nat.le_trans pre.fromRoot le,hi,
    pre.append tail⟩,q⟩

theorem Visit.later {y : Socket} (start : Visit r k root t n z s)
    (last : Visit r k root t m y u) (le : n ≤ m) (diff : s.RIP ≠ u.RIP) : n < m := by
  apply Nat.lt_of_le_of_ne le
  intro eq
  subst m
  exact diff (start.here.agree.regs.rip.trans last.here.agree.regs.rip.symm)

theorem Visit.backed (h : Visit r k root t n z s) (view : ViewAt r k t) :
    Slot.Backed s.external.ram := by
  have lo := h.lo
  have hi := h.hi
  have live := view.backed 0 n lo (by omega) h.here.user
  intro x valid
  have mem := h.here.agree.bytes x.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at mem
  have addr : (Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    Window.translates.mpr ⟨valid,rfl⟩
  have same := (mapped_read s.external addr).symm.trans mem
  have ok := live _ (userByteAddress_in_slot (h.here.mapped _ valid))
  exact (congrArg Option.isSome same).trans ok

theorem Active.preserve (live : Active r k root t n z s) (view : ViewAt r k t)
    (next : Visit r k root t m z u) (same : SameTransport s u)
    (le : n ≤ m) (low : CleanLow r n m) :
    Active r k root t m z u := by
  obtain ⟨q,net⟩ := live.peer
  exact ⟨next,live.online,live.setup.advance le (NoReset.low low),q,
    net.preserve next.reach same (.backed (next.backed view))⟩

theorem Segment.trace (path : Segment s u)
    (run : ServiceTrace.Run r k t) (start : Visit r k root t n z s) :
    Stopped r k root t ∨ ∃ m, n ≤ m ∧ Visit r k root t m z u ∧ CleanLow r n m := by
  induction path generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,start,CleanLow.empty⟩
  | step edge _ ordinary write low =>
    have result := AppSend.lowStep run start.lo start.hi start.here edge low.1 low.2 write.protect
      (Ordinary.target ordinary) (fun _ dst => Ordinary.observe ordinary dst)
    rcases start.toPrefix.follow result with cut | ⟨m,le,pre,_,_,_,_,last,below⟩
    · exact .inl cut
    exact .inr ⟨m,le,⟨pre,last,start.reach⟩,below⟩
  | join _ _ left right =>
    rcases left start with cut | ⟨i,li,mid,first⟩
    · exact .inl cut
    rcases right mid with cut | ⟨m,lm,last,second⟩
    · exact .inl cut
    exact .inr ⟨m,Nat.le_trans li lm,last,CleanLow.join first second⟩

theorem Segment.progress (path : Segment s u)
    (run : ServiceTrace.Run r k t) (start : Visit r k root t n z s) (diff : s.RIP ≠ u.RIP) :
    Stopped r k root t ∨ ∃ m, n < m ∧ Visit r k root t m z u ∧ CleanLow r n m := by
  rcases path.trace run start with cut | ⟨m,le,last,low⟩
  · exact .inl cut
  exact .inr ⟨m,start.later last le diff,last,low⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
