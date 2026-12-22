import Kernel.Proofs.ProcessFileStatResult
import Kernel.Proofs.ProcessFilesMkdirDelta
import Kernel.Proofs.FamilyFilesChmodTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open SlotModel.FsRun.FamilyFiles (Scratch scratchRecords leafHistory)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (VStatTick)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c d : PlatformState} {i : Fin 16} {j l t : Nat} {ip : Addr} {o : StepObs}
  {Q : PlatformState → Prop}

theorem statPoolStep (hw : valid w) (hit : VStatTick w e sig i b t c d o) :
    Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external := by
  rcases hit.1 with leaf | resolve | cp
  · exact (SlotModel.ClockRow.checkedOutside (leafHistory leaf).1.kernel).mono
      fun _ hp => poolOutside hw hp
  · exact pathPool hw resolve
  have step := cp.1.1.1.1
  have avoid : SlotModel.SysTransition.StoresAvoid c6iMetalLayout.ramfsPool.contains e sig t c := by
    intro p v mem hp
    have outside := poolOutside hw hp
    have slot := (step.trace.journal mem outside.2 outside.1.1).2.1
    have lo := (c6iMetalLayout_slotBounds i).1
    have hi : p.toNat < 47 * 2^30 := hp.2
    omega
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  exact fr.trans (device_frame_on step.edge ret step.trace.dma
    (SlotModel.SysTransition.trace_bar step.trace) (HighCopy.PoolBacked.off_nic hw))

theorem statMeta (arr : Arrived w e sig b j i ip 8 l h)
    (fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) h.cpu.external c.cpu.external) :
    MetaAgree (traceWith e sig b j).cpu.external c.cpu.external := by
  have metadata : Frame FsRun.Metadata (traceWith e sig b j).cpu.external c.cpu.external :=
    (arr.scalar.tables.mono fun _ hp => .inl hp).trans
      ((scratchRecords fr).mono fun _ hp => FsRun.TableBytes.records (.inl hp))
  exact MetaAgree.of_agreeOn (FsRun.metadata_agreement metadata) (by simp [ramfsInvSupport])

theorem StatVisit.delta (out : StatVisit Q w e sig b j i ip t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i) :
    ProcessView.Files.Delta (traceWith e sig b j) c i := by
  obtain ⟨_,_,h,arr,path,_,_,_,fr,_⟩ := out
  have initial : Frame c6iMetalLayout.ramfsPool.contains
      (traceWith e sig b j).cpu.external (traceWith e sig b (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  refine delta_frame ent.src.resources.tables.boot.fs (statMeta (c := c) arr fr)
    (initial.trans (arr.pool.trans ?_))
  exact path.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains h.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans (statPoolStep ent.here.boot.1 hit)

end Kernel.Proofs.Direct.ProcessFiles
