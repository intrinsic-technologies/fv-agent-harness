import Kernel.Proofs.ProcessFileRegularCountSweep
import Kernel.Proofs.ProcessExecCommitRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c d z f : PlatformState} {k j n l t u q : Nat}

theorem imageBoth (call : AtImageCall w e sig b i a l c)
    (old : both a.cpu.external) : both c.cpu.external := by
  obtain ⟨y,r,x,sw,out,img,mt⟩ := call.route
  have start : both y.ram := by
    rw [sw.ram]
    exact readBoth (execCallFrame _ _) old
  have launch : both x.ram := by
    rw [img.ram]
    exact readBoth (execCallFrame _ _) (closeAllBoth start execSweepRoom out.effect)
  exact readBoth (mt.mem.mono fun _ hp => hp.input) launch

omit [Kernel.Proofs.NetworkConfig] in
theorem restoreBoth {m r : Ram} (fr : Frame (ExecRestoreBytes i) m r) : both m → both r := by
  apply stableBoth
  apply fr.mono
  intro p hp
  apply Or.inl
  rcases hp with (inode | ⟨v,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · exact .inr (.inr (.inr (.inl (.inl (.inr ⟨inode.1,by omega⟩)))))
  · exact .inr (.inr (.inr (.inl (.inr (.inr (.inl ⟨v,row⟩))))))
  · exact .inr (.inl ⟨v,.inr cwd⟩)
  exact .inr (.inl ⟨v,.inl (by unfold Window at state ⊢; omega)⟩)

private theorem bodyBoth (hw : valid w)
    (path : Span e sig (Exec.WithBytes FsRun.Metadata (ExecBodyStep w e sig b i)) l c t d)
    (low : Frame (fun p => ExecHeader p ∧ ExecResetBase p) c.cpu.external d.cpu.external) :
    both c.cpu.external → both d.cpu.external := by
  have kept := path.fold (fun _ x =>
      Frame (fun p => FsRun.Metadata p ∨ Registry.fileBytes p) c.cpu.external x.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ hit => prev.trans fun p hp =>
      hp.elim (hit.2 p) (fun h => ExecBodyStep.kept hw hit.1 p (.inr h)))
  apply stableBoth
  intro p hp
  rcases hp with (inode | ⟨v,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · exact kept p (.inl (.inr ⟨inode.1,by omega⟩))
  · unfold Window at row
    exact kept p (.inr (.inr ⟨by omega,by omega⟩))
  · exact low p ⟨.inr (.inl ⟨v,by unfold Window at cwd ⊢; omega⟩),.inr (.inl ⟨v,.inr cwd⟩)⟩
  exact low p ⟨.inr (.inl ⟨v,by unfold Window at state ⊢; omega⟩),
    .inr (.inl ⟨v,.inl (by unfold Window at state ⊢; omega)⟩)⟩

theorem loadBoth (hw : valid w) (image : ExecImageVisit w e sig b k i j a n l c)
    (path : Span e sig (Exec.WithBytes FsRun.Metadata (ExecBodyStep w e sig b i)) l c t d)
    (after : Frame ExecHeader a.cpu.external d.cpu.external) :
    both c.cpu.external → both d.cpu.external :=
  bodyBoth hw path fun p hp => (after p hp.1).trans (image.frame p hp.1.caller).symm

theorem contextBoth (hw : valid w) (mapped : ExecMapped w e sig b i j a n t d)
    (path : Span e sig (Exec.WithBytes FsRun.Metadata (ExecBodyStep w e sig b i)) t d q f)
    (vec : ExecVectors w e sig b i j a n u z)
    (written : ExecCommitted w e sig b i j a z.cpu.external q f) :
    both d.cpu.external → both f.cpu.external := by
  apply bodyBoth hw path
  intro p hp
  exact (written.frame p (.inl hp.2)).trans
    ((vec.toExecStackState.header p hp.1).trans (mapped.header p hp.1).symm)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
