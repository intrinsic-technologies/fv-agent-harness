import Harness.Proofs.ProcessToolsWorkRoot
import Harness.Proofs.ProcessToolsFirstPath
import Harness.Proofs.ProcessToolsIssue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Call Next BytesAt)
open Harness.Spec.Runtime
open ToolsShared Installer
open _root_.JobChannel.Harness (literal)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {who : Attribution}
    {s w t a u : CPU}

structure FirstMkdir (r : KernelRun) (j : Nat) (u : CPU) : Prop where
  active : Active r j 1 u
  fresh : NoCalls r j
  issue : Issued r 1 j u
  nr : (r.state j).cpu.GPR[0] = 12
  arg : (r.state j).cpu.GPR[7] = 0x10002c0d0
  mode : (r.state j).cpu.GPR[6] = 493
  bytes : BytesAt (r.state j) 1 0x10002c0d0 [47,119,111,114,107,47,98,105,110,0]

theorem StartupTrap.evidence (h : StartupTrap w t a u) (active : Active r j 1 u)
    (fresh : NoCalls r j) (issue : Issued r 1 j u) : FirstMkdir r j u := by
  refine ⟨active,fresh,issue,active.rax.trans h.trap.nr,
    (active.equal.regs.gpr 7).symm.trans h.trap.ptr,
    (active.equal.regs.gpr 6).symm.trans h.trap.mode,?_⟩
  exact (buffer_iff active.project active.maps (a := 0x10002c0d0)
    (bs := literal "/work/bin" ++ [0]) (by unfold Area; decide)).mp h.trap.name

theorem BeforeMkdir.step (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (lo : k ≤ j) (hi : j < k+n) (h : BeforeMkdir r k j s w t a u) :
    (¬ Call large r.state 1 j ∧
      ∀ l ≤ k+n, Next r.state 1 j l → ∃ v, BeforeMkdir r k l v w t a u) ∨
      FirstMkdir r j u := by
  cases h.path with
  | cons test step tail =>
    have miss := (motion j lo hi _ _ h.active step).1
    refine .inl ⟨miss,?_⟩
    intro l bound next
    obtain ⟨same,v,active,path⟩ := Path.advance motion owns lo bound next h.active step test tail
    exact ⟨v,active,h.fresh.next next miss,same.trans h.quiet,path,h.setup⟩
  | nil =>
    rcases h.active.issue kernel cov pv lo hi h.setup.mem
      (i := 0x225d) (by decide) h.setup.trap.atTrap.rip with ⟨miss,stay⟩ | issue
    · refine .inl ⟨miss,?_⟩
      intro l bound next
      have same := taken_same owns next.start next.away (Nat.le_of_lt next.order) bound
        (fun call _ _ => miss call)
      exact ⟨_,stay l bound next,h.fresh.next next miss,same.trans h.quiet,.nil _,h.setup⟩
    · exact .inr (h.setup.evidence h.active h.fresh issue)

theorem FirstMkdir.number (h : FirstMkdir r j u) : ProcessView.Files.Number (r.state j) 1 := by
  left
  rw [h.nr]
  decide

theorem FirstMkdir.returned (h : FirstMkdir r j u) (hist : ProcessView.Files.History large r.state k (k+n))
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state 1 j l)
    (applied : ∀ t ≤ k+n, ProcessView.Files.Applied r.state j t →
      (r.state t).cpu.GPR[0] = 0 ∨ (r.state t).cpu.GPR[0] = -17) :
    (r.state l).cpu.GPR[0] = 0 ∨ (r.state l).cpu.GPR[0] = -17 := by
  obtain ⟨t,lt,published,same,_⟩ := hist.returned 1 j l lo hi h.issue.call h.number next
  rw [same]
  exact applied t (Nat.le_trans (Nat.le_of_lt lt) hi) published

end JobChannel.HTTPS.Agent.ProcessTools
