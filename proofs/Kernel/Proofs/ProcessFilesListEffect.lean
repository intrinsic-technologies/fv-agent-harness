import Kernel.Proofs.ProcessFilesListResult
import Kernel.Proofs.ProcessFileRegular

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem listEffectFor (domain : DomainAtCall w e sig b) (regular : FileAtCall w e sig b) :
    EffectFor w e sig b 11 := by
  intro i j t hb cov call nr _ app
  by_cases cap : Transport.procField ProcessView.link (traceWith e sig b j) i
      ProcessView.link.procFsCapOff = 0
  · exact (deniedApplied hb cov call (by rw [nr]; unfold CheckedNumber; decide) cap app).2
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  have dom := domain hb (cov.mono app.order) call
  have kinds : Listing.Kinds (traceWith e sig b j) i :=
    fun _ _ held => (regular hb (cov.mono app.order) call held).2
  have num := nr
  rw [pre] at dom kinds cap num
  obtain ⟨m,le,applied,stop,out⟩ := Listing.result ent issued num cap dom kinds app.order seen
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  obtain ⟨_,_,_,change,_,_,arr,span⟩ := stop
  have metadata := change.tables.mono (Q := FsRun.Metadata) fun _ hp => .inl hp
  have first : Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external
      (Checked.Execution.traceWith e sig b (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  have delta := delta_frame (i := i) ent.src.resources.tables.boot.fs
    (MetaAgree.of_agreeOn (FsRun.metadata_agreement metadata) (by simp [ramfsInvSupport]))
    ((first.trans arr.pool).trans (Listing.pool hb.1 span))
  rw [← pre,← sim.state cov] at delta out
  refine ⟨delta,?_,?_⟩
  · rcases out with neg | ok
    · exact .inl neg
    right
    simp only [ProcessView.Files.Success,nr]
    exact ok
  · intro mkdir
    exact absurd (nr.symm.trans mkdir) (by decide)

theorem listHandler (domain : DomainAtCall w e sig b) (regular : FileAtCall w e sig b) :
    ListHandler w e sig b :=
  ⟨listEffectFor domain regular,listWordsFor⟩

end Kernel.Proofs.Direct.ProcessFiles
