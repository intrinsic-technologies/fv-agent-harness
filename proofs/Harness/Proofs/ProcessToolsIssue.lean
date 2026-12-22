import Harness.Proofs.ProcessToolsResume
import Harness.Proofs.ProcessTransportConnectIssue
import Harness.Spec.Tools.Effects

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView (Call User Next Registers)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessBoundary (pendingNmi_kernel)
open JobChannel.Startup JobChannel.CoreTransfer
open ToolsShared ToolsTrace Harness.Spec.Runtime
open Harness.Proofs.ProcessSlotTransport (CodeAt guestSyscall)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l i : Nat} {p : Fin 16} {s : CPU}

def syscallSites : List Nat :=
  [0x1b,0xa8,0x139,0x25d,0x2c4] ++ Harness.Spec.ToolsEffects.trapSites

private theorem syscallBytes : ∀ i ∈ syscallSites,
    (i + 2 ≤ 0x2324 ∧ ToolsElf.atOffset (0x1000+(i+0)) = 15 ∧
      ToolsElf.atOffset (0x1000+(i+1)) = 5) ∧ needed (pcAt i + 2) = 0 := by
  decide +kernel

theorem syscallCode (mem : Loaded s.external) (site : i ∈ syscallSites)
    (ip : s.RIP = pcAt i) : CodeAt s [15,5] ∧ needed (BitVec.add s.RIP (2#64)) = 0 := by
  obtain ⟨⟨bound,a,b⟩,zero⟩ := syscallBytes i site
  have found : Slice ToolsElf.image i [15,5] := by
    refine ToolsElf.sectionAt ⟨bound,?_⟩
    rintro ⟨u,hu⟩
    change u < 2 at hu
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · exact a
    · exact b
  have code := slice_code ToolsElf.startup (mem.text s rfl) found
  refine ⟨?_,by rw [ip]; exact zero⟩
  intro u hu
  rw [ip]
  exact (code _ (mem_codeRange _ _ u hu)).2

structure Issued (r : KernelRun) (p : Fin 16) (j : Nat) (s : CPU) : Prop where
  call : Call large r.state p j
  rcx : (r.state (j+1)).cpu.GPR[1] = BitVec.add s.RIP (2#64)
  flags : needed (BitVec.add s.RIP (2#64)) = 0

theorem Active.issue (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : j < k+n) (h : Active r j p s)
    (mem : Loaded s.external) (site : i ∈ syscallSites) (ip : s.RIP = pcAt i) :
    (¬ Call large r.state p j ∧ ∀ l ≤ k+n, Next r.state p j l → Active r l p s) ∨
      Issued r p j s := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have now := cov.mono (show j+1 ≤ k+n from hi)
  by_cases event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .NMI_Event
  · obtain ⟨del,priv⟩ := pendingNmi_kernel boot now h.user event h.clear.movss h.clear.singleStep
    refine .inl ⟨no_call_nmi kernel now del,?_⟩
    intro l bound next
    obtain ⟨sample,clear,_⟩ :=
      h.toSample.stutter pin_eq_pinned kernel cov pv lo bound next h.clear del priv
    exact ⟨sample,clear⟩
  obtain ⟨code,zero⟩ := syscallCode mem site ip
  obtain ⟨call,rcx⟩ :=
    guestSyscall boot now h.user event h.clear.singleStep h.equal h.maps.window code
  rw [pin_eq_pinned] at call
  exact .inr ⟨call,rcx,zero⟩

theorem Issued.returned (issue : Issued r p j s) (regs : Registers r.state j l) :
    (r.state l).cpu.RIP = BitVec.add s.RIP (2#64) ∧ needed (r.state l).cpu.RIP = 0 := by
  have ip := regs.ip.trans issue.rcx
  exact ⟨ip,(congrArg needed ip).trans issue.flags⟩

theorem Issued.resume (issue : Issued r p j s) (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state p j l)
    (stable : ProcessView.nr r.state j ∈ ProcessTools.ordinaryCalls)
    (noOut : ∀ a, ¬ ProcessView.output (r.state j) p a) (h : Sample r j p s) :
    CallReturn r p j l ∧ Active r l p (withVectors (childGuest s r l) r l) := by
  have ret := call_return kernel cov pv lo hi next issue.call stable
  exact ⟨ret,ret.resume pv lo hi h noOut (issue.returned ret.regs).2⟩

end JobChannel.HTTPS.Agent.ProcessTools
