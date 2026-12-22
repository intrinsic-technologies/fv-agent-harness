import Kernel.Proofs.ProcessFilesCloseValue
import Kernel.Proofs.ProcessFilesRelease
import Kernel.Proofs.ProcessFilesPhysical

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition (PidStep)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l : Nat} {ip : Addr}

theorem inodeInput {p : Addr} (h : Window 0x222ae0 0x206800 p) : Inputs p := by
  unfold Window at h
  exact FsRun.Records.input (FsRun.TableBytes.records (.inl (.inr ⟨h.1,by omega⟩)))

variable [Kernel.Proofs.NetworkConfig]

theorem CloseAt.survive (ans : CloseAt w e sig b j i ip t c) :
    Survive (Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,src,_,_,x,y,_,_,fresh,hd,_,_,_,_,_,_,_,_,_,ex,_,vm⟩ := ans
  refine Survive.trans ?_ ((Survive.close ex SlotModel.FsRecovery.SysClose.room).trans
    (Survive.of_frame (vm.mem.mono fun _ hp => inodeInput hp)))
  apply Survive.of_frame
  intro p hp
  have area : FsRun.Metadata p := .inr ⟨hp.1,by unfold Window at hp; omega⟩
  rw [hd.mem]
  exact (fresh.afterPush.frame p (metaOut area)).trans (src.frame p (inodeInput hp))

theorem CloseAt.pool (ans : CloseAt w e sig b j i ip t c)
    (hw : valid w) (initial : Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external
      (Checked.Execution.traceWith e sig b (j+1)).cpu.external) :
    Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨k,a,pre,_,m,h,_,_,hist,avoid,_⟩ := ans
  have span : Span e sig (PidStep w e sig) k a m h :=
    hist.map fun _ _ _ _ _ step => .inr step
  apply (initial.trans (poolSpan hw (pre.trans span))).trans
  exact avoid.fold (fun _ z => Frame c6iMetalLayout.ramfsPool.contains h.cpu.external z.cpu.external)
    (Frame.refl _) (fun _ _ _ _ prev _ step =>
      prev.trans ((SlotModel.ClockRow.checkedOutside step.1.kernel).mono fun _ hp => poolOutside hw hp))

theorem closeApplied (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 5)
    (app : Applied (traceWith e sig b) j t) :
    ProcessView.Files.Effect (traceWith e sig b) i j t := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := closeResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  have pool := ans.pool hb.1 (ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))
  have delta := ans.survive.delta (p := i) ent.src.resources.tables.boot.fs pool
  have value := ans.value
  rw [← pre,← sim.state cov] at delta value
  refine ⟨delta,?_,?_⟩
  · rcases value with bad | ⟨zero,cleared⟩
    · exact .inl (by rw [bad]; decide)
    right
    simp only [ProcessView.Files.Success,nr]
    exact ⟨congrArg BitVec.toNat zero,cleared⟩
  · intro mkdir
    exact absurd (nr.symm.trans mkdir) (by decide)

end Kernel.Proofs.Direct.ProcessFiles
