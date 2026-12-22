import Harness.Proofs.ProcessToolsMainReadVisit
import Harness.Proofs.ProcessToolsMainInput
import Harness.Proofs.ProcessToolsCommandCuts

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open ToolsShared Harness.Spec.Runtime Harness.Spec.Headline
open _root_.JobChannel.Harness (Frame stream)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {s t : CPU} {fs : List Frame} {f : Frame}

theorem beginInput {v : BitVec 32} (done : Installer.MainResult s v)
    (ret : ReturnPC s.external) (empty : Pipes.taken r k (j-k) .command = []) :
    ∃ u, Path OffGate s u ∧ ((v = 0 ∧ ExitTrap u) ∨ (v ≠ 0 ∧ Receiving r k j [] u)) := by
  obtain ⟨a,path,hit⟩ := installed done ret
  rcases hit with ⟨zero,ip,reg⟩ | ⟨success,ip,reg,words⟩
  · obtain ⟨u,p,exit⟩ := failed ip reg.loaded reg.sp reg.ret
    exact ⟨u,path.join p,.inl ⟨zero,exit⟩⟩
  obtain ⟨u,p,mem,trap⟩ := firstHeader ip reg
  have buf := descriptorSame (initialDescriptor reg.loaded words) mem
  exact ⟨u,path.join p,.inr ⟨success,[],empty,.prefixBytes trap buf Resident.nil⟩⟩

theorem restartInput (reg : Registers s) (buf : ProcessResults.Descriptor s)
    (ip : Binary.Site ToolsElf.preludeCode s 0x77) (count : gpr s 8 = 0)
    (seen : Pipes.taken r k (j-k) .command = stream fs) :
    ∃ u, Path OffGate s u ∧ Receiving r k j fs u := by
  obtain ⟨u,p,mem,trap⟩ := header (n := 0) ip reg count (by decide)
  exact ⟨u,p,[],by rw [List.append_nil,seen],.prefixBytes trap (descriptorSame buf mem) Resident.nil⟩

structure InputFlow (r : KernelRun) (k j : Nat) (fs : List Frame) (s : CPU) : Prop where
  active : Active r j 1 s
  prior : Channels r k j
  plan : AfterRead r k j fs s

theorem InputFlow.visit (h : InputFlow r k j fs s) : CommandVisit r k j := by
  refine .inl ⟨s,h.active,?_⟩
  obtain ⟨t,path,goal⟩ := h.plan
  cases path with
  | cons guard _ _ => exact guard
  | nil =>
    rcases goal with exit | read | ⟨f,ready⟩
    · apply below_gate
      rw [exit.site.rip]
      decide
    · exact read.off
    · apply below_gate
      rw [ready.site.rip]
      decide

private theorem Complete.quiet (h : Complete r k j fs s f) (next : Next r.state 1 j l)
    (same : Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command)
    (miss : ¬ Call large r.state 1 j) : Complete r k l fs s f :=
  ⟨h.toRegisters,h.past.quiet next same miss,h.valid,h.site,h.buffer,h.flag,h.tag,h.len,h.size,h.data⟩

theorem InputFlow.step (h : InputFlow r k j fs s) (kernel : Kernel)
    (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (ok : ∀ f ∈ fs, f.ok .command)
    (lo : k ≤ j) (hi : j < k+n) :
    (∃ f, Complete r k j fs s f) ∨
    ((Call large r.state 1 j → ParentCall r k j ∧ ProcessView.nr r.state j ∈ [0,25] ∧
        ¬ ToolIO.FileNumber (r.state j) 1) ∧
      ∀ l ≤ k+n, Next r.state 1 j l → ∃ u, InputFlow r k l fs u) := by
  obtain ⟨t,path,goal⟩ := h.plan
  cases path with
  | cons guard step tail =>
    have miss := (motion j lo hi _ _ h.active step).1
    refine .inr ⟨fun c => (miss c).elim,?_⟩
    intro l bound next
    obtain ⟨_,hist,_⟩ := pv.pipes
    obtain ⟨same,u,active,p⟩ := Path.advance motion (command_issues kernel cov hist)
      lo bound next h.active step guard tail
    refine ⟨u,active,h.prior.quiet next miss,t,p,?_⟩
    rcases goal with exit | ⟨raw,seen,part⟩ | ⟨f,done⟩
    · exact .inl exit
    · exact .inr (.inl ⟨raw,same.trans seen,part⟩)
    · exact .inr (.inr ⟨f,done.quiet next same miss⟩)
  | nil =>
    rcases goal with exit | read | done
    · right
      rcases exit.issue kernel cov pv lo hi h.active with ⟨miss,stay⟩ | ⟨_,number,last⟩
      · exact ⟨fun c => (miss c).elim,fun l bound next =>
          ⟨s,stay l bound next,h.prior.quiet next miss,s,.nil _,.inl exit⟩⟩
      refine ⟨?_,fun l bound next => (last l next.order bound next.stop).elim⟩
      intro _
      have nr25 := h.active.rax.trans exit.nr
      have clear : ToolIO.NoNetwork (r.state j) 1 := by
        rw [ToolIO.NoNetwork,nr25]
        exact ⟨by decide,by decide,fun bad => ((by decide : (25 : Word) ≠ 30) bad).elim⟩
      refine ⟨.ordinary (by rw [number]; decide) clear,by rw [number]; decide,?_⟩
      unfold ToolIO.FileNumber
      rw [nr25]
      simp
    · right
      rcases read.issue kernel first cov pv ok lo hi h.active h.prior with
        ⟨miss,stay⟩ | ⟨_,op,parent,noFile,back⟩
      · refine ⟨fun c => (miss c).elim,?_⟩
        intro l bound next
        obtain ⟨active,again,prior⟩ := stay l bound next
        exact ⟨s,active,prior,s,.nil _,.inr (.inl again)⟩
      refine ⟨fun _ => ⟨parent,by rw [op]; decide,noFile⟩,?_⟩
      intro l bound next
      obtain ⟨active,plan,prior⟩ := back l bound next
      exact ⟨guest r l,active,prior,plan⟩
    · exact .inl done

end JobChannel.HTTPS.Agent.ProcessTools.Main
