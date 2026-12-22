import Harness.Proofs.ProcessTransportCursorClock

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {j k n t i : Nat} {s u x a : Slot.CPU}
  {cfg : FilterConfig} {z : Socket}

section
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

structure InsideBio (r : KernelRun) (start stop : Nat) : Prop extends NoSend r start stop where
  below : ∀ j, start ≤ j → j < stop → serviceUser r j = true → ¬ mbedCode (r.state j).cpu.RIP

namespace InsideBio
variable {b c : Nat}

theorem empty : InsideBio r j j := ⟨.empty, fun _ le lt => by omega⟩

theorem part (quiet : NoSend r j b) (low : ¬ mbedCode (r.state j).cpu.RIP)
    (away : Away r.state 0 j b) : InsideBio r j b := by
  refine ⟨quiet, ?_⟩
  intro l lo hi user
  rcases Nat.eq_or_lt_of_le lo with rfl | lt
  · exact low
  · exact False.elim (away l lt hi (_root_.Harness.Proofs.ServiceObservable.serviceUser_iff.mp user))

theorem join (left : InsideBio r j b) (right : InsideBio r b c) : InsideBio r j c := by
  refine ⟨left.toNoSend.join right.toNoSend, ?_⟩
  intro l lo hi
  rcases Nat.lt_or_ge l b with before | later
  · exact left.below l lo before
  · exact right.below l later hi

end InsideBio

theorem CertStep.beforeLibrary [zone : SiteScope] (edge : CertStep s u) : ¬ mbedCode s.RIP := by
  obtain ⟨op,rip,_,_,_,low,_⟩ := edge.certified
  have addr : (pcAt op.off).toNat = 0x100000000 + op.off := by
    change ((0x100000000 : BitVec 64) + BitVec.ofNat 64 op.off).toNat = _
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat,
      show (0x100000000 : BitVec 64).toNat = 0x100000000 by rfl] <;> omega
  intro inside
  simp only [mbedCode,mbedPc,Bool.and_eq_true,decide_eq_true_eq] at inside
  have hi := inside.1
  change 0x100004c6e ≤ s.RIP.toNat at hi
  rw [rip,addr] at hi
  omega

theorem Linked.retryBio (h : Linked r k n t cfg z s) (p : Horizon r k t)
    {P : Nat → Prop}
    (classify : ∀ j, k+n ≤ j → j < t → Boundary r j s → P j ∨ Interrupted r j t)
    (site : CallbackSite s.RIP) (low : ¬ mbedCode s.RIP) :
    WireFromTls r t ∨
      ∃ m, n ≤ m ∧ k+m < t ∧ Linked r k m t cfg z s ∧ P (k+m) ∧ InsideBio r (k+n) (k+m) := by
  suffices go : ∀ fuel m : Nat, n ≤ m → t ≤ k+m+fuel → Linked r k m t cfg z s →
      InsideBio r (k+n) (k+m) → WireFromTls r t ∨ ∃ l, n ≤ l ∧ k+l < t ∧ Linked r k l t cfg z s ∧ P (k+l) ∧ InsideBio r (k+n) (k+l) from
    go t n (Nat.le_refl _) (by omega) h .empty
  intro fuel
  induction fuel with
  | zero =>
    intro m lo bound link quiet
    exact .inl (link.finish p.kernel p.cov p.first (by have := link.bound; omega))
  | succ fuel ih =>
    intro m lo bound link quiet
    by_cases lt : k+m < t
    · rcases classify (k+m) (by omega) lt link.toBoundary with hit | ⟨miss,gap | ⟨le,i⟩⟩
      · exact .inr ⟨m,lo,lt,link,hit,quiet⟩
      · have away : Away r.state 0 (k+m) t := by first | exact gap | exact gap.1
        exact .inl (link.toAtCut.parked p.kernel p.cov p.first link.bound link.user away
          (fun call => False.elim (miss call)))
      · have next := link.interrupt (m := m+2) p.frames i.next le rfl miss i.regs i.flags i.mem i.clear
        exact ih (m+2) (by omega) (by omega) next (quiet.join
          (.part (.delayed i.next.away (by omega) (link.agree.regs.rip ▸ site))
            (link.agree.regs.rip ▸ low) i.next.away))
    · exact .inl (link.finish p.kernel p.cov p.first (by have := link.bound; omega))

theorem Linked.stepBio [zone : SiteScope] (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (edge : CertStep s u) :
    WireFromTls r t ∨ ∃ m, n < m ∧ Linked r k m t cfg z u ∧ InsideBio r (k+n) (k+m) := by
  rcases h.retryBio p (P := fun j => Boundary r (j+1) u)
    (fun j lo => run edge j (by omega)) edge.region edge.beforeLibrary with done | ⟨m,le,lt,link,dest,quiet⟩
  · exact .inl done
  · exact .inr ⟨m+1,by omega,link.retire p.frames lt edge dest,quiet.join
      (.part (.step edge link.toBoundary dest) (link.agree.regs.rip ▸ edge.beforeLibrary)
        (by intro i lo hi; omega))⟩

theorem Linked.walkBio [zone : SiteScope] (h : Linked r k n t cfg z s) (p : Horizon r k t)
    (run : Simulates r k t) (walk : CertWalk s u) :
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Linked r k m t cfg z u ∧ InsideBio r (k+n) (k+m) := by
  induction walk generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,h,.empty⟩
  | cons edge _ ih =>
    rcases h.stepBio p run edge with done | ⟨m,lt,next,q⟩
    · exact .inl done
    rcases ih next with done | ⟨l,le,last,rst⟩
    · exact .inl done
    · exact .inr ⟨l,by omega,last,q.join rst⟩

end

theorem Linked.clockBio [zone : SiteScope] (h : Linked r k n t cfg z a) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t) (call : CertClockCall s x a i) :
    WireFromTls r t ∨ ∃ m b value, n < m ∧ Linked r k m t cfg z b ∧
      (physicalEnv r k t).syscall a b ∧ Clock.Response a b value ∧ InsideBio r (k+n) (k+m) := by
  have site : CallbackSite a.RIP := by rw [call.request.pos.ip]; decide
  have low : ¬ mbedCode a.RIP := by rw [call.request.pos.ip]; unfold mbedCode mbedPc; decide
  rcases h.retryBio p (P := fun j => Entered r j t a)
      (fun j lo hi atJ => dispatch (by omega) hi atJ (codeAt call.request.pos Ops.pinned279))
      site low with done |
    ⟨d,lo,lt,here,entry,prior⟩
  · exact .inl done
  have number := here.toBoundary.number (i := 32) call.request.syscall
  rcases here.nonSend p entry (by rw [number]; decide) with done | ⟨m,ord,hi,ret,cut⟩
  · exact .inl done
  have result := view.clock 0 (k+d) (k+m) (by omega) (by omega) entry.call ret.next number
  have live : BoundaryBacked 0 (r.state (k+m)) :=
    view.backed 0 (k+m) (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeClock here.agree call.request.pos.ready here.mapped live
    ret.restore call.request.syscall call.span
  have ip : b.RIP = pcAt 0x27b := by
    rw [back.ip,entry.pc,call.request.pos.ip]
    rfl
  obtain ⟨value,resp⟩ := clockReply (a := a) (b := b) result back.ready ip
    back.sp back.saved back.delta back.result
  have after := ret.boundary view (by omega) hi back
  exact .inr ⟨m,b,value,by omega,⟨after,cut,hi⟩,
    entry.reply here.toBoundary ret hi after,resp,prior.join
      (.part (.kernel entry.call ret.next (here.agree.regs.rip ▸ site))
        (here.agree.regs.rip ▸ low) ret.next.away)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
