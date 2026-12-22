import Harness.Proofs.ProcessTransportCursorVisit
import Harness.Proofs.ProcessTransportConnectIssue
import Kernel.Proofs.ProcessSwitchCallClear
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessPendingNmi

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
open Kernel.Proofs.Direct
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Proofs.ProcessSlotTransport (guestSyscall ExecClear)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {j l k t : Nat} {s : Slot.CPU}

theorem bootPin (r : KernelRun) : Booted pin r.world r.env r.initial := by
  rw [pin_eq_pinned]
  exact r.boot

theorem Horizon.delay (p : Horizon r k t) (view : ViewAt r k t)
    (lo : k ≤ j) (before : Boundary r j s)
    (away : ¬ User r.state (j+1) 0) (miss : ¬ Call large r.state 0 j) :
    Interrupted r j t := by
  refine ⟨miss,?_⟩
  rcases p.next before.user with gap | ⟨l,le,next⟩
  · exact .inl ⟨gap,away⟩
  right
  rcases view.serviceResume j l lo (by omega) next with immed | ⟨_,eq,regs,flags,mem⟩ | ⟨call,_⟩
  · exact (away (immed ▸ next.stop)).elim
  · subst l
    have fetch := ProcessSwitch.delayedClear (bootPin r) (p.cov.mono le) next (by omega)
    have same : (r.state (j+2)).cpu.RFLAGS = (r.state j).cpu.RFLAGS := by
      change (r.state (j+2)).cpu.RFLAGS = expectedNmiSavedRflags (r.state j).cpu at flags
      rw [flags,expectedNmiSavedRflags,before.clear.repeatClear]
      rfl
    refine ⟨le,next,regs,flags,mem,fetch.1,fetch.2.1,?_,?_,fetch.2.2⟩
    · rw [same]
      exact before.clear.tf
    · rw [same]
      exact before.clear.rf
  · exact (miss call).elim

theorem Horizon.interrupted (p : Horizon r k t) (view : ViewAt r k t)
    (lo : k ≤ j) (lt : j < t) (before : Boundary r j s)
    (event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .NMI_Event) :
    Interrupted r j t := by
  obtain ⟨nmi,zero⟩ := ProcessBoundary.pendingNmi_kernel (bootPin r) (p.cov.mono lt)
    before.user event before.clear.movss before.clear.singleStep
  have miss := p.noCall lt nmi
  exact p.delay view lo before (fun user => absurd (user.1.symm.trans zero) (by decide)) miss

private theorem cleared {f : BitVec 64} {i : Nat} (bit : f.getLsbD i = false) :
    f.extractLsb' i 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro d bound
  obtain rfl : d = 0 := by omega
  rw [BitVec.getLsbD_extractLsb',Nat.add_zero,bit]
  rfl

private theorem restoreBit (ret : ProcessSwitch.ServiceCallResume r.state 0 j l)
    (i : Nat) (tracked : (0x3f7fd5 : BitVec 64).getLsbD i = true)
    (saved : ((0xffffffffffff8cff : BitVec 64) &&& 0x3c7fd7).getLsbD i = false)
    (reserved : (2 : BitVec 64).getLsbD i = false) :
    (r.state l).cpu.RFLAGS.getLsbD i = false := by
  rcases ret with ⟨regs,_⟩ | ⟨_,fresh,_⟩
  · rw [regs.flags,returnFlags,savedFlags]
    simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,reserved,Bool.or_false,Bool.and_assoc]
    rw [BitVec.getLsbD_and] at saved
    rw [saved,Bool.and_false]
  · have eq := congrArg (fun x : BitVec 64 => x.getLsbD i) fresh.flags
    simp only [BitVec.getLsbD_and,tracked,Bool.and_true] at eq
    simpa using eq

theorem Horizon.resumed (p : Horizon r k t) (view : ViewAt r k t)
    (lo : k ≤ j) (hi : l ≤ t) (call : Call pin r.state 0 j)
    (next : Next r.state 0 j l) : Resumed r j l := by
  have fetch := ProcessSwitch.callClear (bootPin r) (p.cov.mono hi) next call
  rw [pin_eq_pinned] at call
  have ret := p.callResume view lo hi call next
  exact ⟨next,ret,fetch.1,fetch.2.1,⟨cleared (restoreBit ret 8 rfl rfl rfl)⟩,
    ⟨cleared (restoreBit ret 16 rfl rfl rfl)⟩,fetch.2.2⟩

theorem Horizon.dispatches (p : Horizon r k t) (view : ViewAt r k t) :
    Dispatches r k t := by
  intro a j lo lt before code
  by_cases event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .NMI_Event
  · exact .inr (p.interrupted view lo lt before event)
  obtain ⟨call,pc⟩ := guestSyscall (bootPin r) (p.cov.mono lt)
    before.user event before.clear.singleStep before.agree before.mapped code
  refine .inl ⟨?_,pc,?_⟩
  · rw [pin_eq_pinned] at call
    exact call
  · rcases p.next before.user with gap | ⟨l,le,next⟩
    · exact .inl gap
    · exact .inr ⟨l,le,p.resumed view lo le call next⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
