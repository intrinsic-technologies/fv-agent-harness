import Harness.Proofs.OfflinePipe
import Harness.Proofs.ProcessTransportCursorClock
import Harness.Proofs.ServiceMainReject

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Proofs.Direct
open _root_.Harness.Proofs.Headline.Offline (Silent)
open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt guestSyscall)
open _root_.Harness.Spec.Runtime (large)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t j i l : Nat} {s u a : Slot.CPU}

theorem Position.issue (x : Position r k t j s) (p : Horizon r k t) (view : ViewAt r k t)
    (code : CodeAt s [15,5]) :
    Silent r k t ∨ ∃ i, j ≤ i ∧ i < t ∧ Position r k t i s ∧ Entered r i t s := by
  rcases skip p view x.lo x.hi x.here with done | ⟨i,lt,span,here,go⟩
  · exact .inl (x.silent.join done.silent)
  obtain ⟨call,pc⟩ := guestSyscall (bootPin r) (p.cov.mono lt)
    here.user go here.clear.singleStep here.agree here.mapped code
  refine .inr ⟨i,span.le,lt,x.next span (Nat.le_of_lt lt) here,?_,pc,?_⟩
  · rw [pin_eq_pinned] at call
    exact call
  · rcases p.next here.user with gap | ⟨l,le,next⟩
    · exact .inl gap
    · exact .inr ⟨l,le,p.resumed view (Nat.le_trans x.lo span.le) le call next⟩

theorem Position.noSend (x : Position r k t j s) (num : nr r.state j ≠ 34)
    (call : Call large r.state 0 j) (gap : Away r.state 0 j l) : Silent r k l := by
  apply x.silent.join
  refine .call call gap ?_
  intro eq
  exact num (congrArg BitVec.toNat eq)

theorem Position.startupHistory (x : Position r k t j s)
    (num : nr r.state j = 32 ∨ nr r.state j = 36)
    (gap : Away r.state 0 j l) : HighSys.History r k l := by
  intro i lo hi call
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact x.history i lo lt call
  · rcases num with n | n <;> rw [eq,n] <;> decide
  · exact (gap i gt hi ⟨call.1,call.2.1⟩).elim

theorem Position.clock (x : Position r k t j a)
    (p : Horizon r k t) (view : ViewAt r k t) (call : CertClockCall s u a i) :
    Silent r k t ∨ ∃ l b value, j < l ∧ Position r k t l b ∧
      (physicalEnv r k t).syscall a b ∧ Clock.Response a b value := by
  rcases x.issue p view (codeAt call.request.pos Ops.pinned279) with
    done | ⟨d,lo,_,y,entry⟩
  · exact .inl done
  have number := y.here.number (i := 32) call.request.syscall
  have quiet {m : Nat} (gap : Away r.state 0 d m) : Silent r k m :=
    y.noSend (by rw [number]; decide) entry.call gap
  rcases entry.later with gap | ⟨l,hi,ret⟩
  · exact .inl (quiet gap)
  have ord := ret.next.order
  have kd := y.lo
  have result := view.clock 0 d l kd (by omega) entry.call ret.next number
  have live : BoundaryBacked 0 (r.state l) :=
    view.backed 0 l (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeClock y.here.agree call.request.pos.ready y.here.mapped live
    ret.restore call.request.syscall call.span
  have ip : b.RIP = pcAt 0x27b := by
    rw [back.ip,entry.pc,call.request.pos.ip]
    rfl
  obtain ⟨value,resp⟩ := clockReply (a := a) (b := b) result back.ready ip
    back.sp back.saved back.delta back.result
  have after := ret.boundary view kd hi back
  exact .inr ⟨l,b,value,by omega,⟨by omega,hi,after,quiet ret.next.away,
    y.startupHistory (.inl number) ret.next.away⟩,⟨d,l,kd,hi,y.here,entry.call,ret.next,after⟩,resp⟩

theorem Position.exit (x : Position r k t j s)
    (p : Horizon r k t) (view : ViewAt r k t) {rc : Nat} (exit : Code.Exit s rc) :
    Silent r k t := by
  rcases x.issue p view (codeAt exit.site Ops.pinned1b) with done | ⟨i,_,lt,y,entry⟩
  · exact done
  have number := y.here.number (i := 25) exit.nr
  rcases entry.later with gap | ⟨l,hi,ret⟩
  · exact y.noSend (by rw [number]; decide) entry.call gap
  · exact (view.exit 0 i y.lo (by omega) entry.call number l ret.next.order
      (by omega) ret.next.stop ret.next.same).elim

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
