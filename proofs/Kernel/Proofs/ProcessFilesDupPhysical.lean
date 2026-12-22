import Kernel.Proofs.ProcessFilesDupValue
import Kernel.Proofs.ProcessFilesDupRelease

variable [Kernel.Proofs.NetworkConfig]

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

theorem DupAt.survive (ans : DupAt w e sig b j i ip t c) :
    Survive (Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,a,_,src,_,h,x,y,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,v,post,_,_,vm⟩ := ans
  have sp : (view h).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide),fresh.spAt]
  refine Survive.trans ?_ ((Survive.dup sp post).trans
    (Survive.of_frame (vm.mem.mono fun _ hp => inodeInput hp)))
  apply Survive.of_frame
  apply (DupAt.enter src fresh hd mt).mono
  intro p hp
  exact .inl (.inr ⟨hp.1,by unfold Window at hp; omega⟩)

theorem DupAt.pool (ans : DupAt w e sig b j i ip t c)
    (hw : valid w) (initial : Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external
      (Checked.Execution.traceWith e sig b (j+1)).cpu.external) :
    Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨k,a,pre,_,m,h,_,_,_,hist,avoid,_⟩ := ans
  have span : Span e sig (PidStep w e sig) k a m h :=
    hist.map fun _ _ _ _ _ step => .inr step
  apply (initial.trans (poolSpan hw (pre.trans span))).trans
  exact avoid.fold (fun _ z => Frame c6iMetalLayout.ramfsPool.contains h.cpu.external z.cpu.external)
    (Frame.refl _) (fun _ _ _ _ prev _ step =>
      prev.trans ((SlotModel.ClockRow.checkedOutside step.1.kernel).mono fun _ hp => poolOutside hw hp))

theorem dupApplied {o : ProcessView.Files.Description} {u : ProcessView.Files.Inode}
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 28)
    (held : ProcessView.Files.File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (app : Applied (traceWith e sig b) j t) :
    ProcessView.Files.Effect (traceWith e sig b) i j t := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := dupResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  have pool := ans.pool hb.1 (ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))
  have delta := ans.survive.delta (p := i) ent.src.resources.tables.boot.fs pool
  have value := ans.value (o := o) (u := u) (by rw [← pre]; exact held)
  rw [← pre,← sim.state cov] at delta value
  refine ⟨delta,?_,?_⟩
  · rcases value with bad | ⟨ret,alias⟩
    · exact .inl (by rw [bad]; decide)
    right
    simp only [ProcessView.Files.Success,nr]
    exact ⟨congrArg BitVec.toNat ret,o,u,held,alias⟩
  · intro mkdir
    exact absurd (nr.symm.trans mkdir) (by decide)

end Kernel.Proofs.Direct.ProcessFiles
