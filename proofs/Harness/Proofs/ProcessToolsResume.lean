import Harness.Proofs.ProcessToolsFollow
import Harness.Proofs.ProcessPinned
import Harness.Proofs.ProcessToolsClear
import Harness.Proofs.ProcessToolsChild
import Kernel.Proofs.ProcessLaunchVisit
import Kernel.Proofs.ProcessSwitchCallClear

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.ProcessView (Call User Next Registers FirstVisit Unchanged)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open JobChannel.Startup JobChannel.CoreTransfer
open ToolsShared ToolsTrace Harness.Spec.Runtime
open Harness.Proofs.ProcessSlotTransport (ExecClear)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {p : Fin 16} {s : CPU}

theorem follows_pinned {forms : Forms} (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (sim : Harness.Proofs.ProcessSlotTransport.SlotTransportFor forms) (sites : SiteForms forms) :
    Follows r k n p :=
  follows pin_eq_pinned kernel cov pv sim sites

theorem active_first (visits : Kernel.Proofs.Direct.ProcessLaunch.FreshVisits)
    (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (img : r.world.elfTools = ToolsElf.image) (lo : k ≤ j) (hi : j ≤ k+n)
    (vis : FirstVisit r.state 1 j) :
    Active r j 1 (guest r j) ∧ (guest r j).RIP = Startup.entry ∧
      stackPtr (guest r j) = 0x103feffc0 ∧ Loaded (guest r j).external := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have fetch := Kernel.Proofs.Direct.ProcessLaunch.firstVisitClear visits boot first cov
    1 (by decide) j hi vis
  have fresh := (pv.launch.initial 1 (by decide) j hi vis).1
  obtain ⟨h,ip,sp,mem⟩ := first_sample pv img lo hi vis
  exact ⟨⟨h,fresh_clear fresh fetch⟩,ip,sp,mem⟩

structure CallReturn (r : KernelRun) (p : Fin 16) (j l : Nat) : Prop where
  next : Next r.state p j l
  call : Call large r.state p j
  regs : Registers r.state j l
  frame : ProcessView.Frame p (r.state j) (r.state l) (ProcessView.output (r.state j) p)
  clear : ExecClear (r.state l).cpu

theorem call_return (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state p j l)
    (call : Call large r.state p j) (stable : ProcessView.nr r.state j ∈ ProcessTools.ordinaryCalls) :
    CallReturn r p j l := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have issued : Call pin r.state p j := by rw [pin_eq_pinned]; exact call
  have fetch := Kernel.Proofs.Direct.ProcessSwitch.callClear boot (cov.mono hi) next issued
  rcases next_call kernel cov pv lo hi next call with ⟨regs,frame⟩ | ⟨execve,_⟩
  · exact ⟨next,call,regs,frame (.inl stable),returned_clear regs fetch⟩
  · rw [execve] at stable
    exact absurd stable (by decide)

theorem CallReturn.resume (ret : CallReturn r p j l)
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (h : Sample r j p s)
    (noOut : ∀ a, ¬ ProcessView.output (r.state j) p a)
    (zero : needed (r.state l).cpu.RIP = 0) :
    Active r l p (withVectors (childGuest s r l) r l) := by
  have ok : ReadyToStep (childGuest s r l) := h.ready.of_fixedPart rfl rfl
  have here : At r l p (childGuest s r l) := by
    refine ⟨ret.next.stop.1,pv.root p l (Nat.le_trans lo (Nat.le_of_lt ret.next.order)) hi ret.next.stop,
      rfl,rfl,?_⟩
    intro a live
    have eq := ret.frame.bytes _ (userByteAddress_in_slot (h.maps a live)) (noOut _)
    exact eq.trans (h.project.ram a live)
  exact ⟨sample_of_resume here ret.next.stop (h.maps.frame ret.frame) ok zero,ret.clear⟩

end JobChannel.HTTPS.Agent.ProcessTools
