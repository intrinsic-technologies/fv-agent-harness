import Harness.Proofs.ProcessToolsMainInput
import Harness.Proofs.ProcessToolsMainChannels
import Harness.Proofs.ProcessToolFds

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open ToolsShared Harness.Spec.Runtime Harness.Spec.Headline
open _root_.JobChannel.Harness (Frame)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k j l n : Nat} {s : CPU} {raw : Bytes} {fs : List Frame}

theorem Reading.offer (h : Reading raw s) : Loaded s.external ∧ gpr s 0 = 0 ∧ gpr s 7 = 0 ∧
    ∃ pc ∈ syscallSites, s.RIP = pcAt pc ∧ (pc = 0xa8 ∨ pc = 0x139) := by
  cases h with
  | prefixBytes trap _ _ =>
    exact ⟨trap.loaded,trap.call.number,trap.call.fd,0xa8,by decide,trap.site.rip,.inl rfl⟩
  | bodyBytes trap _ _ =>
    exact ⟨trap.loaded,trap.call.number,trap.call.fd,0x139,by decide,trap.site.rip,.inr rfl⟩

theorem Receiving.off (h : Receiving r k j fs s) : OffGate s := by
  obtain ⟨_,_,part⟩ := h
  obtain ⟨_,_,_,pc,_,ip,which⟩ := part.offer
  apply below_gate
  rw [ip]
  rcases which with rfl | rfl <;> decide

private theorem resumed (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (ok : ∀ f ∈ fs, f.ok .command) (lo : k ≤ j) (hi : l ≤ k+n)
    (next : Next r.state 1 j l) (active : Active r j 1 s) (issued : Issued r 1 j s)
    (ep : ProcessView.Endpoint r.state 1 j (Pipes.index .command) false)
    (h : Receiving r k j fs s) :
    Active r l 1 (guest r l) ∧ AfterRead r k l fs (guest r l) := by
  obtain ⟨raw,seen,part⟩ := h
  cases part with
  | prefixBytes trap desc old =>
    have short := trap.size
    have headerBase : (0x103feff83 : Word).toNat = 0x103feff83 := rfl
    have addr := offsetNat 0x103feff83 raw.length (by omega)
    have back := receive kernel cov pv lo hi next active issued ep trap.call
      (by unfold Area; omega) (by omega)
    exact ⟨back.active,trap.received desc old seen back⟩
  | @bodyBytes xs head _ trap desc old =>
    have short := trap.more
    have size := (acceptedSize trap.accepted).2
    have inputBase : (0x10001c0d0 : Word).toNat = 0x10001c0d0 := rfl
    have addr := offsetNat 0x10001c0d0 xs.length (by omega)
    have back := receive kernel cov pv lo hi next active issued ep trap.call
      (by unfold Area; omega) (by omega)
    exact ⟨back.active,trap.received desc old ok lo next seen back⟩

theorem Receiving.issue (h : Receiving r k j fs s) (kernel : Kernel)
    (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (ok : ∀ f ∈ fs, f.ok .command) (lo : k ≤ j) (hi : j < k+n)
    (active : Active r j 1 s) (prior : Channels r k j) :
    (¬ Call large r.state 1 j ∧ ∀ l ≤ k+n, Next r.state 1 j l →
      Active r l 1 s ∧ Receiving r k l fs s ∧ Channels r k l) ∨
    (Issued r 1 j s ∧ ProcessView.nr r.state j = 0 ∧ ParentCall r k j ∧
      ¬ ToolIO.FileNumber (r.state j) 1 ∧
      ∀ l ≤ k+n, Next r.state 1 j l →
        Active r l 1 (guest r l) ∧ AfterRead r k l fs (guest r l) ∧ Channels r k l) := by
  obtain ⟨raw,seen,part⟩ := h
  obtain ⟨loaded,number,fd,pc,site,ip,_⟩ := part.offer
  rcases active.issue kernel cov pv lo hi loaded site ip with ⟨miss,stay⟩ | issued
  · refine .inl ⟨miss,?_⟩
    intro l bound next
    obtain ⟨_,hist,_⟩ := pv.pipes
    have same := taken_same (command_issues kernel cov hist) next.start next.away
      (Nat.le_of_lt next.order) bound (fun call _ _ => miss call)
    exact ⟨stay l bound next,⟨raw,same.trans seen,part⟩,prior.quiet next miss⟩
  have zero := active.rax.trans number
  have op : ProcessView.nr r.state j = 0 := congrArg BitVec.toNat zero
  have sel : (r.state j).cpu.GPR[7] = 0 := (active.equal.regs.gpr 7).symm.trans fd
  have ep := prior.command kernel first cov pv (Nat.le_of_lt hi) issued.call sel
  have pipe := Harness.Proofs.ProcessToolFiles.endpoint_pipe ep
  have ordinary : ParentCall r k j := by
    refine .ordinary (by rw [op]; decide) ?_
    rw [ToolIO.NoNetwork,zero]
    exact ⟨by decide,by decide,fun bad => ((by decide : (0 : Word) ≠ 30) bad).elim⟩
  refine .inr ⟨issued,op,ordinary,?_,?_⟩
  · unfold ToolIO.FileNumber
    rw [zero]
    simp [pipe]
  · intro l bound next
    obtain ⟨after,goal⟩ := resumed kernel cov pv ok lo bound next active issued ep ⟨raw,seen,part⟩
    exact ⟨after,goal,prior.next next (fun _ => ⟨ordinary,by omega⟩)⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
