import Kernel.Proofs.ProcessFilePoolExecTail
import Kernel.Proofs.ProcessFilePoolClose
import Kernel.Proofs.ProcessFilePoolDescriptions
import Kernel.Proofs.FamilyExecSlotCleanup
import Kernel.Proofs.NicAdminCleanupTables

namespace Kernel.Proofs.Direct.ProcessFilePool.Image
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open SlotModel.ProcessRun (releasedRam)
open SlotModel.FsRecovery.Close (Retains UsedAt)
open SlotModel.FaultDispatch (CleanupStep)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick)
open ProcessFiles (FileKeep)
open ProcessFiles.Exec (WithBytes CleanupWith)
open ProcessOutside.ScheduleProof (SchedulerOf)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c f : PlatformState} {k j l m u : Nat} {ip : Addr}

theorem fromSweep {s : TraceStates} (lo : l ≤ u) (hi : u ≤ m)
    (path : ReleasePath s l u) (nodes : Generations s l u)
    (balance : FsRun.Balanced (s u).cpu.external) (post : Keeps s u m)
    (live : Occupied (s m)) : Keeps s l m := by
  intro fd o inode held
  exact nodes.finish post lo hi (Descriptions.extend (path.descriptions lo balance) post lo) live held

variable [Kernel.Proofs.NetworkConfig]

theorem afterDrop (occ : OccupiedAtUser) (schedule : SchedulerOf Surviving atUser)
    (cleanup : CleanupWith FsRun.Metadata)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (v : ExecFailed w e sig b i j a l f)
    (visit : SlotModel.ReleaseVisit w e sig i i 0x123fe70 0x201c48 l f u c)
    (retains : Retains f.cpu.external c.cpu.external)
    (span : Span e sig (ExecReleaseTick w e sig f i) l f u c)
    (sub : ∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view f) i 0x123fe70) q)
    (actual : traceWith e sig b u = c) (cov : CoveredPrefix e sig b m)
    (part : Interval (traceWith e sig b) k m) (ku : k < u) (le : u ≤ m) :
    Keeps (traceWith e sig b) u m := by
  have hb := ent.here.boot
  have h := visit.entry
  have raw := cleanup (k := u) (sig := sig) hb.2.1 h.selected h.pc h.sp execExitStack
    h.regs.proc h.regs.idx h.paging visit.current (fun _ => h.cr3.trans (v.rootFrom cut))
  have plan := (Resume.PlanCost.recount raw h.cost).map
    (Q := WithBytes FileKeep (CleanTick w e sig b)) fun _ _ _ _ edge hit =>
      ⟨hit.1.1.clean edge,
        joinMetadata ((hit.1.1.frame hb.1).mono fun _ hp => .inl (.inr hp)) hit.1.2⟩
  obtain ⟨t,z,path,hi,_,time,out⟩ :=
    KeyHandoff.before_user plan.history.toPrefix actual (cov.mono le)
      (fun hit => (RunGuardCold.cleanGuarded hb.1 hit.1).priv) le part.user
  have reset := path.map (Q := CleanupStep w e sig) fun _ _ _ _ _ step => step.1.1.1
  have orphan : ExecOrphan w e sig i l f t z :=
    ⟨visit.steps.trans reset,h.active execExitStack v.selected.image visit.steps reset out,
      u,c,visit,retains,span,sub,path.map (fun _ _ _ _ _ step => CleanTick.tick step.1),time⟩
  have pre : Span e sig (ExecCleanupTick w e sig b f i) l f t z :=
    (span.map (Q := ExecCleanupTick w e sig b f i) fun _ _ _ _ _ step => .inl step).trans
      (path.map fun _ _ _ _ _ step => .inr step.1)
  obtain ⟨_,atZ,steps⟩ := path.traced actual (cov.mono le)
  have head : Keeps (traceWith e sig b) u t :=
    keepsOfFrames fun q low high => (steps q low high).2
  intro fd o inode held
  exact head.trans (afterOrphan occ schedule ent cut words v orphan pre atZ cov part
    (by omega) hi) (by omega) held

end Kernel.Proofs.Direct.ProcessFilePool.Image
