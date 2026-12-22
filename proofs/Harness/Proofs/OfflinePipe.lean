import Harness.Proofs.OfflineReplay
import Harness.Proofs.ProcessTransportHighSysSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Proofs.Direct
open _root_.Harness.Proofs.Headline.Offline (Silent)
open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt guestSyscall)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff arrival_iff)
open _root_.Harness.Spec.Runtime (large)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t j i l : Nat} {s u : Slot.CPU} {port : Code.Port}

structure Position (r : KernelRun) (k t j : Nat) (s : Slot.CPU) : Prop where
  lo : k ≤ j
  hi : j ≤ t
  here : Boundary r j s
  silent : Silent r k j
  history : HighSys.History r k j

theorem Position.start (hi : k ≤ t) (here : Boundary r k s) : Position r k t k s :=
  ⟨Nat.le_refl _,hi,here,.empty,fun _ lo hi => by omega⟩

theorem Position.next (x : Position r k t j s) (span : Ordinary r j l)
    (hi : l ≤ t) (dest : Boundary r l u) : Position r k t l u := by
  refine ⟨Nat.le_trans x.lo span.le,hi,dest,x.silent.join span.silent,?_⟩
  intro a lo lt call
  rcases Nat.lt_or_ge a j with before | later
  · exact x.history a lo before call
  · exact (span.free a later lt call).elim

theorem Position.walk (x : Position r k t j s)
    (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (path : CertWalk s u) (dest : Outside u) :
    Silent r k t ∨ ∃ l, j ≤ l ∧ Position r k t l u := by
  rcases follow p view forms path dest x.lo x.hi x.here with done | ⟨l,hi,span,here⟩
  · exact .inl (x.silent.join done.silent)
  · exact .inr ⟨l,span.le,x.next span hi here⟩

theorem syscallKernel (p : Horizon r k t) (lt : j < t)
    (here : Boundary r j s) (code : CodeAt s [15,5]) :
    (r.state (j+1)).cpu.CPL = 0 := by
  by_cases pending : Pending r j
  · exact (ProcessBoundary.pendingNmi_kernel (bootPin r) (p.cov.mono lt)
      here.user pending here.clear.movss here.clear.singleStep).2
  exact (guestSyscall (bootPin r) (p.cov.mono lt) here.user pending
    here.clear.singleStep here.agree here.mapped code).1.2.2.1

theorem retries (p : Horizon r k t) (code : CodeAt s [15,5])
    (retry : HighSys.Retries r i j s) (hi : j ≤ t) : Ordinary r i j := by
  have no : ∀ a, i ≤ a → a < j → ¬ Call large r.state 0 a :=
    fun a lo lt call => (retry.prior a lo lt ⟨call.1,call.2.1⟩).2 call
  refine ⟨retry.order,⟨?_,fun a lo lt c => (no a lo lt c).elim⟩,no⟩
  intro a lo lt
  apply Bool.eq_false_iff.mpr
  intro arrival
  obtain ⟨src,dst,_⟩ := arrival_iff.mp arrival
  have here := (retry.prior a lo lt (serviceUser_iff.mp src)).1
  have kernel := syscallKernel p (Nat.lt_of_lt_of_le lt hi) here code
  exact (by decide : (3 : Int) ≠ 0) ((serviceUser_iff.mp dst).1.symm.trans kernel)

theorem pipeNumber (req : HighSys.Request port s) (here : Boundary r j s) :
    Kernel.Spec.Machine.gpr (r.state j).cpu 0 ≠ 34 := by
  have eq : gpr s 0 = (r.state j).cpu.GPR[0] := here.agree.regs.gpr ⟨0,by decide⟩
  change (r.state j).cpu.GPR[0] ≠ 34
  rw [← eq,req.number]
  cases port <;> decide

theorem Position.stopped (x : Position r k t i s) (p : Horizon r k t)
    (req : HighSys.Request port s) (halt : HighSys.Stopped r i t s) :
    Silent r k t := by
  obtain ⟨j,hi,retry,gap⟩ := halt
  have code := codeAt req.site port.pin
  have prior := x.silent.join (retries p code retry hi).silent
  rcases Nat.eq_or_lt_of_le hi with eq | lt
  · exact eq ▸ prior
  · exact prior.join (.away gap (by rw [syscallKernel p lt retry.here code]; decide)
      (fun _ => pipeNumber req retry.here))

theorem Position.returned (x : Position r k t i s) (p : Horizon r k t)
    (req : HighSys.Request port s) {bs : Bytes}
    (ret : HighSys.Returned r k i t l port s u bs) : Position r k t l u := by
  obtain ⟨j,retry,entered,back⟩ := ret.issue
  have hi := Nat.le_trans (Nat.le_of_lt back.next.order) ret.bound
  have prior := x.silent.join (retries p (codeAt req.site port.pin) retry hi).silent
  exact ⟨Nat.le_trans x.lo (Nat.le_of_lt ret.later),ret.bound,ret.here,
    prior.join (.call entered.call back.next.away (pipeNumber req retry.here)),ret.history⟩

theorem Position.pipe (x : Position r k t i s) (p : Horizon r k t)
    (first : FirstUser r.state k) (view : ViewAt r k t)
    (calls : HighSys.BoundaryCalls) (req : HighSys.Request port s) :
    Silent r k t ∨ ∃ l u bs, i < l ∧ Position r k t l u ∧
      Http.Cpu.At u (port.site + 2) ∧ Code.Port.Trap (physicalEnv r k t) s u bs := by
  rcases calls p first view x.lo x.hi x.history x.here req with halt | ⟨l,u,bs,ret⟩
  · exact .inl (x.stopped p req halt)
  · exact .inr ⟨l,u,bs,ret.later,x.returned p req ret,ret.site,ret.trap⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
