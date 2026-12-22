import Kernel.Proofs.ProcessFileBytesPaths
import Kernel.Proofs.ProcessFilesMkdirDelta

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.Resolve (CallTickS)
open RunGuardCold.Fresh (RepliedW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {a c : PlatformState} {o : StepObs}

theorem resolvePriv (hit : CallTickS w e sig k a c o) : a.cpu.CPL = 0 :=
  hit.elim (fun copy => copy.1.1.1.1.priv.1) fun walk => walk.1.1.kernel.priv.1

def ModeKeep (p : Addr) : Prop :=
  SlotModel.SysTransition.History.Protected p ∨
    ∃ i, i < 256 ∧ Window (inodeAddr i).toNat 8296 p ∧
      (i < 3 ∨ p.toNat < (inodeAddr i).toNat + 16 ∨ (inodeAddr i).toNat + 20 ≤ p.toNat)

def ModeStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Registry.PC.Avoid.Step ModeKeep w e sig k a c o ∨
    CallTickS w e sig k a c o ∧ Frame FsRun.Metadata a.cpu.external c.cpu.external

theorem ModeStep.priv (hit : ModeStep w e sig k a c o) : a.cpu.CPL = 0 :=
  hit.elim (fun write => write.1.kernel.priv.1) fun resolve => resolvePriv resolve.1

theorem ModeStep.region (hw : valid w) (hit : ModeStep w e sig k a c o) (u : Files.Inode) :
    Frame (Region u) a.cpu.external c.cpu.external := by
  rcases hit with write | ⟨resolve,metadata⟩
  · intro p hp
    rcases hp with head | pages | pool
    · apply write.1.frame
      right
      refine ⟨u.val,u.isLt,?_⟩
      rw [inodeAddr_toNat u.isLt]
      unfold Window at head ⊢
      omega
    · apply write.1.frame
      right
      refine ⟨u.val,u.isLt,?_⟩
      rw [inodeAddr_toNat u.isLt]
      unfold Window at pages ⊢
      omega
    exact SlotModel.ClockRow.checkedOutside write.1.kernel p (ProcessFiles.poolOutside hw pool)
  exact Region.ofFrames metadata (ProcessFiles.pathPool hw resolve) u

theorem chmodRow (dispatch : Dispatch) (deny : DenyWithPeers) (answer : ProcessFilePool.WideAnswer)
    (schedule : ResumeAnswer)
    (body : ∀ {w e sig b j i n ip l h}, PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n ip → ProcessFiles.Arrived w e sig b j i ip 10 l h →
      ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0 →
      ∃ m, Resume.PlanCost e sig (ModeStep w e sig) (14+m) l h (fun t c =>
        RepliedW w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)) :
    NonWriteRow (fun n => n = 10) := by
  intro w e sig b i v n ip j ent call eq cov adj
  by_cases cap : ProcessRun.field (traceWith e sig b i) v ProcessRun.lm.procFsCapOff = 0
  · exact filePlan schedule ent cov adj
      (deny ent call (by rw [eq]; unfold ProcessFiles.CheckedNumber; decide) cap)
  apply fromArrival ent cov adj (dispatch ent call eq (by decide)) (fun hit => hit.1)
    (fun hit => tickRegion hit)
  intro l h _ arrived lo hi atL kept
  obtain ⟨m,one⟩ := body ent call arrived cap
  apply fromBody answer schedule ent call cov adj lo hi atL kept one (by omega)
    (fun tick => ModeStep.priv tick)
  rintro t c ⟨rp,nb⟩ path
  refine ⟨rp,nb,?_⟩
  intro _ u _ k left right
  exact ModeStep.region ent.here.boot.1 ((path.traced atL (cov.mono hi)).2.2 k left right) u

theorem mkdirRow (dispatch : Dispatch) (deny : DenyWithPeers) (answer : ProcessFilePool.WideAnswer)
    (schedule : ResumeAnswer)
    (body : ∀ {w e sig b j i n ip l h}, PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n ip → ProcessFiles.Arrived w e sig b j i ip 12 l h →
      ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0 →
      ∃ m, Resume.PlanCost e sig (CallTickS w e sig) (17+m) l h (fun t c =>
        RepliedW w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        ∀ p, p < 256 → inoSize c.cpu.external p ≠ 0 →
          Span e sig (fun _ a d _ => Frame (Window (inodeAddr p).toNat 8296)
            a.cpu.external d.cpu.external) l h t c)) :
    NonWriteRow (fun n => n = 12) := by
  intro w e sig b i v n ip j ent call eq cov adj
  by_cases cap : ProcessRun.field (traceWith e sig b i) v ProcessRun.lm.procFsCapOff = 0
  · exact filePlan schedule ent cov adj
      (deny ent call (by rw [eq]; unfold ProcessFiles.CheckedNumber; decide) cap)
  apply fromArrival ent cov adj (dispatch ent call eq (by decide)) (fun hit => hit.1)
    (fun hit => tickRegion hit)
  intro l h _ arrived lo hi atL kept
  obtain ⟨m,one⟩ := body ent call arrived cap
  apply fromBody answer schedule ent call cov adj lo hi atL kept one (by omega)
    (fun tick => resolvePriv tick)
  rintro t c ⟨rp,nb,slots⟩ path
  refine ⟨rp,nb,?_⟩
  intro state u live k left right
  rw [state,ProcessFiles.size_read] at live
  have nonempty : inoSize c.cpu.external u.val ≠ 0 := by
    intro empty
    rw [empty] at live
    exact Nat.lt_irrefl 0 live
  have headers := ((slots u.val u.isLt nonempty).traced atL (cov.mono hi)).2.2 k left right
  have backing := ProcessFiles.pathPool ent.here.boot.1
    ((path.traced atL (cov.mono hi)).2.2 k left right)
  intro p hp
  rcases hp with head | pages | pool
  · apply headers
    rw [inodeAddr_toNat u.isLt]
    unfold Window at head ⊢
    omega
  · apply headers
    rw [inodeAddr_toNat u.isLt]
    unfold Window at pages ⊢
    omega
  exact backing p pool

end Kernel.Proofs.Direct.ProcessFileBytes
