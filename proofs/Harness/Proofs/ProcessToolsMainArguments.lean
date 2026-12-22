import Harness.Proofs.ProcessToolsMainInstall
import Harness.Proofs.ProcessWorkPathsBytes
import Harness.Proofs.ProcessWorkOpenSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word natWord)
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next User)
open ToolsShared ToolsArgs ToolsEffects Installer Harness.Spec.Runtime Harness.Spec.Headline
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessToolFiles (OpenUse OpenRecord OpenHistory recover_open)
open Harness.Proofs.ProcessWorkspace (OpenTwo mappedWorkPath)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l i off : Nat} {v : BitVec 32} {e : Entry}
    {z s y a u b : CPU} {value : Word}

private theorem installRdi (h : Active r j 1 u) : (r.state j).cpu.GPR[7] = gpr u 7 :=
  (h.equal.regs.gpr 7).symm

private theorem installRsi (h : Active r j 1 u) : (r.state j).cpu.GPR[6] = gpr u 6 :=
  (h.equal.regs.gpr 6).symm

private theorem installRdx (h : Active r j 1 u) : (r.state j).cpu.GPR[2] = gpr u 2 :=
  (h.equal.regs.gpr 2).symm

theorem SavedCall.name (h : SavedCall z i e v) (active : Active r j 1 u)
    (diff : Changed z.external u.external Below) (ptr : gpr u 7 = pcAt e.addr)
    (workDir : ProcessView.Files.AtPath (r.state j).cpu.external [literal "work"] KernelRamfs.INO_WORK) :
    ToolIO.WorkPath (r.state j) 1 (r.state j).cpu.GPR[7].toNat (Workspace.work e.path) := by
  have mem := List.mem_of_getElem? h.call.entry
  obtain ⟨area,_,high⟩ := nameRange mem
  have row := entry_here h.call.mem h.call.words h.call.entry
  have data := diff.bytes row.path (by omega) (by unfold Below StackBelow; intros; omega)
  rw [installRdi active,ptr]
  exact mappedWorkPath workDir (manifestSafe e mem).2.1 ((buffer_iff active.project active.maps area).mp data)

theorem SavedCall.openArgs (h : SavedCall z i e v) (active : Active r j 1 u)
    (trap : OpenTrap z a u e)
    (workDir : ProcessView.Files.AtPath (r.state j).cpu.external [literal "work"] KernelRamfs.INO_WORK) :
    ToolIO.Arguments (r.state j) 1 (.openFile 2 (Workspace.work e.path) Workspace.replaceFlags e.mode) := by
  have small := (fileRange (List.mem_of_getElem? h.call.entry)).1
  refine ⟨?_,h.name active trap.diff trap.pathArg workDir,?_,.inr rfl,?_⟩
  · rw [active.rax,trap.nr]; rfl
  · rw [installRsi active,trap.flags]
    decide
  · rw [installRdx active,trap.mode,natWord (by omega)]

theorem SavedCall.modeArgs (h : SavedCall z i e v) (active : Active r j 1 u)
    (pre : ChmodCall z s e) (trap : ChmodTrap s a u e)
    (workDir : ProcessView.Files.AtPath (r.state j).cpu.external [literal "work"] KernelRamfs.INO_WORK) :
    ToolIO.Arguments (r.state j) 1 (.chmod (Workspace.work e.path) e.mode) := by
  have small := (fileRange (List.mem_of_getElem? h.call.entry)).1
  have diff : Changed z.external u.external Below :=
    pre.diff.trans (trap.diff.widen (by unfold FullArea Below StackBelow; intros; omega))
  refine ⟨?_,h.name active diff trap.ptr workDir,?_⟩
  · rw [active.rax,trap.nr]; rfl
  · rw [installRsi active,trap.mode,natWord (by omega)]

def FileRef (r : KernelRun) (k j : Nat) (e : Entry) : Prop :=
  ∃ h, OpenUse r k j 2 (Workspace.work e.path) h

theorem FileRef.next (h : FileRef r k j e) (kernel : Kernel) (cov : r.Covered l)
    (edge : Next r.state 1 j l)
    (kept : Call large r.state 1 j → ProcessView.nr r.state j = 1) : FileRef r k l e := by
  obtain ⟨m,lo,call,op,named,pid,t,le,first,ok,fd,stable⟩ := h
  have same := (tools_pid kernel (cov.mono (Nat.le_of_lt edge.order)) edge.start).trans
    (tools_pid kernel cov edge.stop).symm
  refine ⟨m,lo,call,op,named,pid.trans same,t,Nat.le_trans le (Nat.le_of_lt edge.order),
    first,ok,fd,?_⟩
  intro q lower upper issued
  rcases Nat.lt_trichotomy q j with prev | eq | after
  · exact stable q lower prev issued
  · subst q
    rw [kept issued]
    decide
  · exact (edge.away q after upper ⟨issued.1,issued.2.1⟩).elim

theorem FileRef.start (kernel : Kernel) (cov : r.Covered (k+n))
    (files : ProcessView.Files.History large r.state k (k+n)) (two : OpenTwo r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (hit : Call large r.state 1 j) (edge : Next r.state 1 j l)
    (op : (r.state j).cpu.GPR[0] = 4)
    (named : ToolIO.WorkPath (r.state j) 1 (r.state j).cpu.GPR[7].toNat (Workspace.work e.path))
    (result : gpr b 0 = (r.state l).cpu.GPR[0]) (ok : (gpr b 0).msb = false) :
    gpr b 0 = 2 ∧ FileRef r k l e := by
  have number : ProcessView.Files.Number (r.state j) 1 := by
    unfold ProcessView.Files.Number
    rw [op]
    exact .inl (by decide)
  obtain ⟨t,before,app,returned,_⟩ := files.returned 1 j l lo hi hit number edge
  have nonneg : (r.state l).cpu.GPR[0].toInt ≥ 0 := by
    rw [← result,BitVec.toInt_eq_toNat_of_msb ok]
    exact Int.natCast_nonneg _
  have bound := Nat.lt_of_lt_of_le edge.order hi
  have fd : (r.state l).cpu.GPR[0].toNat = 2 := by
    rw [returned] at nonneg ⊢
    exact two j lo bound hit op t (Nat.le_trans (Nat.le_of_lt before) hi) app nonneg
  have pid := (tools_pid kernel (cov.mono (Nat.le_of_lt bound)) edge.start).trans
    (tools_pid kernel (cov.mono hi) edge.stop).symm
  exact ⟨result.trans (BitVec.eq_of_toNat_eq fd),
    j,lo,hit,op,named,pid,l,Nat.le_refl _,edge,nonneg,fd,fun _ _ _ _ => by omega⟩

theorem FileRef.writeArgs (held : FileRef r k j e) (h : SavedCall z i e v)
    (full : FullCall z y e 2) (trap : Offered y u e 2 off) (active : Active r j 1 u)
    (files : ProcessView.Files.History large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (hi : j ≤ k+n) (count : Nat) :
    ToolIO.Arguments (r.state j) 1 (.write 2 (e.file.data.drop off) count) ∧
    OpenRecord r k j 1 (.write 2 (e.file.data.drop off) count) := by
  obtain ⟨m,used⟩ := held
  have fd := (recover_open files outside kept hi active.user used).1
  obtain ⟨bytes,span,len⟩ := trap.toWriting.suffix full h.call
  have small := (fileRange (List.mem_of_getElem? h.call.entry)).2.1
  refine ⟨⟨?_,?_,fd,?_,?_⟩,rfl,Workspace.work e.path,m,used⟩
  · rw [active.rax,trap.nr]; rfl
  · rw [installRdi active,trap.desc]; rfl
  · rw [installRdx active,trap.size,natWord (by omega),len]
  · rw [installRsi active,trap.ptr]
    exact ((virtual_iff active.project span).trans (observable_iff active.maps span)).mp bytes

theorem FileRef.closeArgs (held : FileRef r k j e) (trap : CloseTrap z u e 2 value)
    (active : Active r j 1 u) (files : ProcessView.Files.History large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (hi : j ≤ k+n) :
    ToolIO.Arguments (r.state j) 1 (.close 2) ∧ OpenRecord r k j 1 (.close 2) := by
  obtain ⟨m,used⟩ := held
  have fd := (recover_open files outside kept hi active.user used).1
  refine ⟨⟨?_,?_,fd⟩,rfl,Workspace.work e.path,m,used⟩
  · rw [active.rax,trap.nr]; rfl
  · rw [installRdi active,trap.desc]; rfl

end JobChannel.HTTPS.Agent.ProcessTools.Main
