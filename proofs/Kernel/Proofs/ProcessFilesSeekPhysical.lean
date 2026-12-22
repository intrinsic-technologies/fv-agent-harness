import Kernel.Proofs.ProcessFilesSeekValue
import Kernel.Proofs.ProcessFilesPhysical

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open ProcessView.Files (Applied File Inode Description offset mode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j t : Nat} {o : Description} {u : Inode}

theorem metaTable {m n : Ram} (fr : Frame FsRun.TableBytes m n) : MetaAgree m n := by
  apply MetaAgree.of_agreeOn (reads := ramfsInvSupport) _ (by simp [ramfsInvSupport])
  exact FsRun.metadata_agreement (fr.mono fun _ hp => .inl hp)

variable [Kernel.Proofs.NetworkConfig]

theorem seekApplied (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 6)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (app : Applied (traceWith e sig b) j t) :
    let m := (traceWith e sig b j).cpu.external
    ProcessView.Files.Delta (traceWith e sig b j) (traceWith e sig b t) i ∧
    ((ofKind m o.val = 2 ↔ mode m u &&& 0o170000 = 0o40000) →
      offset m o < 2^63 → ProcessView.Files.Effect (traceWith e sig b) i j t) := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := seekResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  have pool := ans.pool hb.1 (ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))
  have rt := ent.src.resources.tables
  have fs := rt.boot.fs
  obtain ⟨result,fr⟩ := ans.decision rt (o := o) (u := u) (by rw [← pre]; exact held)
  rw [← pre,← sim.state cov] at result fr pool
  rw [← pre] at fs
  have delta := delta_frame (x := traceWith e sig b j) (y := traceWith e sig b t) (i := i) fs
    (metaTable ((SlotModel.SysSeek.Decision.fields _ _).trans (fr.mono fun _ hp => .inl hp))) pool
  refine ⟨delta,fun dir low => ⟨delta,?_,?_⟩⟩
  · by_cases bad : (traceWith e sig b t).cpu.GPR[0].toInt < 0
    · exact .inl bad
    right
    simp only [ProcessView.Files.Success,nr]
    exact seekValue held dir low fs result fr (by omega)
  · intro mkdir
    exact absurd (nr.symm.trans mkdir) (by decide)

end Kernel.Proofs.Direct.ProcessFiles
