import Harness.Proofs.ProcessToolsFirstRequest
import Harness.Proofs.ProcessToolsOpen

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Next)
open ToolsShared ToolsArgs ToolsEffects Installer Harness.Spec.Runtime
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {p : Fin 16} {who : Attribution}
    {s w t a u b z : CPU} {i : Nat} {e : Entry} {v : BitVec 32}

def unchangedRegs : List Reg := [2,3,4,5,6,7,8,9,10,12,13,14,15]

theorem CallReturn.kept (ret : CallReturn r p j l) (before : Sample r j p s)
    (after : Sample r l p t) :
    ∀ d ∈ unchangedRegs, gpr t d = gpr s d := by
  intro d mem
  simp only [unchangedRegs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change t.GPR[2] = s.GPR[2]
    rw [before.equal.regs.gpr ⟨2,by decide⟩,after.equal.regs.gpr ⟨2,by decide⟩]
    exact ret.regs.gpr 2 (by decide) (by decide)
  · change t.GPR[3] = s.GPR[3]
    rw [before.equal.regs.gpr ⟨3,by decide⟩,after.equal.regs.gpr ⟨3,by decide⟩]
    exact ret.regs.gpr 3 (by decide) (by decide)
  · change t.GPR[4] = s.GPR[4]
    rw [before.equal.regs.gpr ⟨4,by decide⟩,after.equal.regs.gpr ⟨4,by decide⟩]
    exact ret.regs.gpr 4 (by decide) (by decide)
  · change t.GPR[5] = s.GPR[5]
    rw [before.equal.regs.gpr ⟨5,by decide⟩,after.equal.regs.gpr ⟨5,by decide⟩]
    exact ret.regs.gpr 5 (by decide) (by decide)
  · change t.GPR[6] = s.GPR[6]
    rw [before.equal.regs.gpr ⟨6,by decide⟩,after.equal.regs.gpr ⟨6,by decide⟩]
    exact ret.regs.gpr 6 (by decide) (by decide)
  · change t.GPR[7] = s.GPR[7]
    rw [before.equal.regs.gpr ⟨7,by decide⟩,after.equal.regs.gpr ⟨7,by decide⟩]
    exact ret.regs.gpr 7 (by decide) (by decide)
  · change t.GPR[8] = s.GPR[8]
    rw [before.equal.regs.gpr ⟨8,by decide⟩,after.equal.regs.gpr ⟨8,by decide⟩]
    exact ret.regs.gpr 8 (by decide) (by decide)
  · change t.GPR[9] = s.GPR[9]
    rw [before.equal.regs.gpr ⟨9,by decide⟩,after.equal.regs.gpr ⟨9,by decide⟩]
    exact ret.regs.gpr 9 (by decide) (by decide)
  · change t.GPR[10] = s.GPR[10]
    rw [before.equal.regs.gpr ⟨10,by decide⟩,after.equal.regs.gpr ⟨10,by decide⟩]
    exact ret.regs.gpr 10 (by decide) (by decide)
  · change t.GPR[12] = s.GPR[12]
    rw [before.equal.regs.gpr ⟨12,by decide⟩,after.equal.regs.gpr ⟨12,by decide⟩]
    exact ret.regs.gpr 12 (by decide) (by decide)
  · change t.GPR[13] = s.GPR[13]
    rw [before.equal.regs.gpr ⟨13,by decide⟩,after.equal.regs.gpr ⟨13,by decide⟩]
    exact ret.regs.gpr 13 (by decide) (by decide)
  · change t.GPR[14] = s.GPR[14]
    rw [before.equal.regs.gpr ⟨14,by decide⟩,after.equal.regs.gpr ⟨14,by decide⟩]
    exact ret.regs.gpr 14 (by decide) (by decide)
  · change t.GPR[15] = s.GPR[15]
    rw [before.equal.regs.gpr ⟨15,by decide⟩,after.equal.regs.gpr ⟨15,by decide⟩]
    exact ret.regs.gpr 15 (by decide) (by decide)

theorem FirstMkdir.resume (h : FirstMkdir r j u) (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : ProcessView.Next r.state 1 j l) :
    ∃ b, Active r l 1 b ∧ Wrapper.Resumed u b ∧ gpr b 0 = (r.state l).cpu.GPR[0] := by
  have stable : ProcessView.nr r.state j ∈ ProcessTools.ordinaryCalls := by rw [ProcessView.nr,h.nr]; decide
  have noOut : ∀ x, ¬ ProcessView.output (r.state j) 1 x := by
    intro x
    rw [ProcessView.output,h.nr]
    exact fun bad => bad
  obtain ⟨ret,active⟩ := h.issue.resume kernel cov pv lo hi next stable noOut h.active.toSample
  refine ⟨_,active,⟨active.ready,active.ip.symm.trans (h.issue.returned ret.regs).1,rfl,?_⟩,
    active.rax.symm⟩
  intro d hd
  exact ret.kept h.active.toSample active.toSample d
    ((show ∀ d ∈ libFixed, d ∈ unchangedRegs by decide) d hd)

structure PendingOpen (b z : CPU) (i : Nat) (e : Entry) (v : BitVec 32) : Prop where
  path : Path OffGate b z
  frame : SetupFrame z
  call : FileCall z i e v

theorem PendingOpen.openTrap (h : PendingOpen b z i e v) :
    ∃ a u, Path OffGate b u ∧ OpenTrap z a u e := by
  obtain ⟨a,u,trap⟩ := h.call.start
  exact ⟨a,u,(h.path.join (.early (.one h.call.site.rip trap.push.trace))).join
    (.late trap.path),trap⟩

end JobChannel.HTTPS.Agent.ProcessTools
