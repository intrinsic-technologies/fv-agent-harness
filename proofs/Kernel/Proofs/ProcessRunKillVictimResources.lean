import Kernel.Proofs.ProcessRunKillVictimService
import Kernel.Proofs.RoleLoaderCleanupKeep
import Kernel.Proofs.NicAdminCleanupExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l q : Nat}
  {d z u f : PlatformState} {p v : Fin 16}

theorem victimKept (out : Kill.InactiveExit w e sig l d p v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    (fr : Frame Inputs u.cpu.external f.cpu.external) :
    RunGuardCold.CleanupKeep.Kept v d.cpu.external f.cpu.external := by
  obtain ⟨_,_,_,atc,orph⟩ := out.splitAt
  obtain ⟨_,rel,mt⟩ := atc.release
  exact (((RunGuardCold.CleanupKeep.released Kill.stack rel).trans
    (mt.mem.mono fun _ hp => hp.input)).trans
    (orph.clean.effect.frame.mono fun _ hp => hp.exit Kill.stack)).trans
    (RunGuardCold.CleanupKeep.orphan mem fr)

theorem victimTables (out : Kill.InactiveExit w e sig l d p v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    (fr : Frame Inputs u.cpu.external f.cpu.external) (pf : Direct.Present f.cpu.external)
    (rt : RuntimeTables w d.cpu.external) : RuntimeTables w f.cpu.external := by
  obtain ⟨_,_,_,atc,orph⟩ := out.splitAt
  obtain ⟨vv,rel,mt⟩ := atc.release
  have r1 := RunGuardCold.CleanupTables.released Kill.stack rel rt
  have fz : Frame TableBytes vv.ram z.cpu.external :=
    (mt.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)).trans
      (orph.clean.effect.frame.mono fun _ hp =>
        RunGuardCold.CleanupTables.tableBytes_offExit Kill.stack hp)
  have rz := r1.fields fz fun r lo hi _ =>
    out.selected.ready.present r (FsRun.Records.input ⟨by omega,by omega⟩)
  have frame : Frame TableBytes z.cpu.external f.cpu.external :=
    (((ProcessRun.Orphan.result_fixed z.cpu.external v 9).mono
      fun _ hp => RunGuardCold.CleanupTables.tableBytes_orphan hp).trans
      (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp))).trans
      (fr.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp))
  exact rz.fields frame fun r lo hi _ => pf r (FsRun.Records.input ⟨by omega,by omega⟩)

theorem victimResources (res : Assembly.Slice.UserResources w d)
    (out : Kill.InactiveExit w e sig l d p v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    (fr : Frame Inputs u.cpu.external f.cpu.external) (pf : Direct.Present f.cpu.external)
    (io : SlotModel.DwordCompare.Write.Resources f.cpu.external)
    (dma : FlowCert.DmaBacked f.cpu.external) :
    Assembly.Slice.UserResources w f := by
  have keep := victimKept out mem fr
  have live : ∀ t, Transport.live ProcessRun.lm f t ↔ t ≠ v ∧ Transport.live ProcessRun.lm d t :=
    out.liveAfter (mem.trans fr)
  obtain ⟨root,cwd⟩ := RunGuardCold.CleanupKeep.transfer res.root res.cwd keep live
  refine ⟨victimTables out mem fr pf res.tables,io,root,dma,cwd,fun t alive => ?_⟩
  obtain ⟨ne,prior⟩ := (live t).mp alive
  exact (res.brk t prior).frame (keep.mono fun _ hp => .inr ⟨t,ne,.inr hp⟩)

end Kernel.Proofs.Direct.SlotModel.ProcessKill
