import Harness.Proofs.ProcessToolsMainFileReply
import Harness.Proofs.ProcessWorkPaths
import Harness.Proofs.ProcessWorkspaceReceipt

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
open ToolsShared ToolsArgs ToolsEffects Installer Harness.Spec.Runtime Harness.Spec.Headline
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessToolFiles (OpenRecord OpenHistory)
open Harness.Proofs.ProcessWorkspace (OpenTwo Receipt workRootAtCall fileNumber_of_arguments)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l i : Nat} {v : BitVec 32} {e : Entry}
    {z s y a u b : CPU} {code : Word} {op : FileOp}

inductive FileTrap (r : KernelRun) (k j : Nat) (z u : CPU) (e : Entry) : FileOp → Prop
  | opening {a : CPU} (trap : OpenTrap z a u e) : FileTrap r k j z u e .opening
  | writing {y : CPU} {off : Nat} (held : FileRef r k j e)
      (full : FullCall z y e 2) (trap : Offered y u e 2 off) :
      FileTrap r k j z u e (.writing off)
  | closing {result : Word} (held : FileRef r k j e) (trap : CloseTrap z u e 2 result) :
      FileTrap r k j z u e (.closing result)
  | mode {s a : CPU} (pre : ChmodCall z s e) (trap : ChmodTrap s a u e) :
      FileTrap r k j z u e .mode

theorem FileTrap.quiet (h : FileTrap r k j z u e op) (kernel : Kernel) (cov : r.Covered l)
    (next : Next r.state 1 j l) (miss : ¬ Call large r.state 1 j) : FileTrap r k l z u e op := by
  cases h with
  | opening trap => exact .opening trap
  | writing held full trap =>
    exact .writing (held.next kernel cov next (fun call => (miss call).elim)) full trap
  | closing held trap =>
    exact .closing (held.next kernel cov next (fun call => (miss call).elim)) trap
  | mode pre trap => exact .mode pre trap

theorem FileTrap.site (h : FileTrap r k j z u e op) (loaded : Loaded z.external) :
    OffGate u ∧ Loaded u.external ∧ ∃ pc ∈ syscallSites, u.RIP = pcAt pc := by
  cases h with
  | opening trap =>
    exact ⟨by unfold OffGate; rw [trap.site.rip]; decide,
      trap.diff.live loaded,0x21f0,by decide,trap.site.rip⟩
  | writing _ full trap =>
    exact ⟨by unfold OffGate; rw [trap.site.rip]; decide,
      trap.diff.live (full.diff.live loaded),0x1072,by decide,trap.site.rip⟩
  | closing _ trap =>
    exact ⟨by unfold OffGate; rw [trap.site.rip]; decide,
      trap.diff.live loaded,0x2219,by decide,trap.site.rip⟩
  | mode pre trap =>
    exact ⟨by unfold OffGate; rw [trap.atTrap.rip]; decide,
      trap.diff.live (pre.diff.live loaded),0x225d,by decide,trap.atTrap.rip⟩

theorem FileTrap.numbers (h : FileTrap r k j z u e op) (active : Active r j 1 u) :
    ProcessView.nr r.state j ∈ [1,4,5,10] ∧
    (ProcessView.nr r.state j = 5 → 2 ≤ (r.state j).cpu.GPR[7].toNat) := by
  unfold ProcessView.nr
  rw [active.rax]
  cases h with
  | opening trap =>
    rw [trap.nr]
    exact ⟨by decide,fun bad => ((by decide : (4 : Word).toNat ≠ 5) bad).elim⟩
  | writing _ _ trap =>
    rw [trap.nr]
    exact ⟨by decide,fun bad => ((by decide : (1 : Word).toNat ≠ 5) bad).elim⟩
  | closing _ trap =>
    have fd : (r.state j).cpu.GPR[7] = 2 := (active.equal.regs.gpr 7).symm.trans trap.desc
    rw [trap.nr,fd]
    decide
  | mode _ trap =>
    rw [trap.nr]
    exact ⟨by decide,fun bad => ((by decide : (10 : Word).toNat ≠ 5) bad).elim⟩

theorem FileTrap.parent (h : FileTrap r k j z u e op) (active : Active r j 1 u) :
    ProcessTools.ParentCall r k j := by
  have numbers := (h.numbers active).1
  have yes : ∀ x ∈ ([1,4,5,10] : List Nat),
      x ∈ [0,1,4,5,8,10,11,12,15,24,25,30] ∧ x ≠ 34 ∧ x ≠ 35 ∧ x ≠ 30 := by decide
  obtain ⟨allowed,a,b,c⟩ := yes _ numbers
  unfold ProcessView.nr at a b c
  exact .ordinary allowed ⟨fun x => a (by rw [x]; rfl),fun x => b (by rw [x]; rfl),
    fun x => (c (by rw [x]; rfl)).elim⟩

structure InstallFacts (r : KernelRun) (k n : Nat) : Prop where
  kernel : Kernel
  first : FirstUser r.state k
  cov : r.Covered (k+n)
  files : ProcessView.Files.History large r.state k (k+n)
  outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m
  kept : OpenHistory r k (k+n)
  updates : ∀ m ≤ n, Kernel.Proofs.Direct.ProcessFiles.Update (fsRam r k) (fsRam r (k+m))
  two : OpenTwo r k n

theorem FileTrap.arguments (h : FileTrap r k j z u e op) (row : SavedCall z i e v)
    (facts : InstallFacts r k n) (lo : k ≤ j) (hi : j < k+n) (active : Active r j 1 u)
    (call : Call large r.state 1 j) (amount : Nat) :
    ToolIO.Arguments (r.state j) 1 (op.operation e amount) ∧
      OpenRecord r k j 1 (op.operation e amount) := by
  have workDir := workRootAtCall facts.cov facts.first facts.updates lo hi call
  cases h with
  | opening trap => exact ⟨row.openArgs active trap workDir,True.intro⟩
  | writing held full trap =>
    exact held.writeArgs row full trap active facts.files facts.outside facts.kept (Nat.le_of_lt hi) amount
  | closing held trap =>
    exact held.closeArgs trap active facts.files facts.outside facts.kept (Nat.le_of_lt hi)
  | mode pre trap => exact ⟨row.modeArgs active pre trap workDir,True.intro⟩

theorem FileTrap.valid (h : FileTrap r k j z u e op) (row : SavedCall z i e v)
    (facts : InstallFacts r k n) (lo : k ≤ j) (hi : j < k+n) (active : Active r j 1 u)
    (call : Call large r.state 1 j) (reply : FileReply r j (k+n) code) : op.valid e code := by
  have args := (h.arguments row facts lo hi active call 0).1
  cases h with
  | opening trap => exact reply.opening facts.two lo hi call (active.rax.trans trap.nr)
  | writing _ full trap =>
    have len := (trap.toWriting.suffix full row.call).2.2
    exact reply.writing facts.cov facts.files lo call args (by rw [len]; exact Nat.sub_pos_of_lt trap.remaining)
  | closing _ _ | mode _ _ => exact True.intro

theorem FileTrap.record (h : FileTrap r k j z u e op) (row : SavedCall z i e v)
    (facts : InstallFacts r k n) (lo : k ≤ j) (hi : j < k+n) (active : Active r j 1 u)
    (empty : Pipes.taken r k (j-k) .command = []) (call : Call large r.state 1 j) :
    ToolIO.FileNumber (r.state j) 1 ∧
      ∃ code, FileReply r j (k+n) code ∧ op.valid e code ∧
        Receipt r k (k+n) (j,1) (.setup i (op.attempt e code)) := by
  obtain ⟨code,reply⟩ := fileReply r j (k+n)
  have good := h.valid row facts lo hi active call reply
  have args := h.arguments row facts lo hi active call
  exact ⟨fileNumber_of_arguments (args 0).1,code,reply,good,FileOp.receipt reply good empty args⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
