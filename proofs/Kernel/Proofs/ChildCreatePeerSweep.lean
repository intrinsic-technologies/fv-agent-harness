import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchExecPeer
import Kernel.Proofs.ProcessExecCommitRows
import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.ProcessSwitchFault

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry ServiceVisits PhysicalTick VisitInvariant)
open SlotModel.ProcessRun.Family
open SlotModel.FsRecovery.Close (Retains saved_three_objects)
open FsRun (TableBytes Records RuntimeTables)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j n l : Nat} {i q : Fin 16} {ip : Addr}

private theorem atImage (call : AtImageCall w e sig b i a l c)
    (ne : (1 : Fin 16) ≠ i) (before : RuntimeTables w a.cpu.external)
    (after : RuntimeTables w c.cpu.external) (old : Exclusive a q) : Exclusive c q := by
  obtain ⟨y,z,t,sw,out,img,mt⟩ := call.route
  have pre : Frame TableBytes a.cpu.external y.ram := by
    rw [sw.ram]
    exact (execCallFrame _ _).mono fun _ hp => TableBytes.records hp
  have post : Frame TableBytes z.ram t.ram := by
    rw [img.ram]
    exact (execCallFrame _ _).mono fun _ hp => TableBytes.records hp
  have last : Frame TableBytes z.ram c.cpu.external :=
    post.trans (mt.mem.mono fun _ hp => Records.input (TableBytes.records hp))
  have sweep : Cursors y.ram z.ram :=
    (Cursors.objects (saved_three_objects execSweepRoom _ _ _ _)).trans
      (Cursors.sweep out.effect.sweep execSweepRoom.loop)
  have kept : Survives a c 1 :=
    ⟨call.peerFds 1 ne,((Retains.of_frame pre).trans
      (out.effect.retains execSweepRoom)).trans (Retains.of_frame last)⟩
  exact ((Cursors.tables pre).trans (sweep.trans (Cursors.tables last))).exclusive
    kept before after old

theorem Exclusive.execImage (old : Exclusive a q)
    (cut : CommitInput w e sig b k i ip j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i) (other : i ≠ 0) (ne : (1 : Fin 16) ≠ i)
    (inode : SlotModel.ProcessRun.ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2)
    (p : ExecProgress w e sig b k i j a) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (execImageCost i (view a)) j a
      (fun l c => ExecImageVisit w e sig b k i j a n l c ∧
        ExecProgress w e sig b k i l c ∧ Exclusive c q) := by
  have at0 := entry.backedVisit.forgetBacking.cut p.physical
  have plan := cut.imagePhysical other inode ordinary at0
    (SlotModel.ProcessRun.ExecPre.execOrigin entry p.guarded)
  apply plan.history.weaken
  rintro t y ⟨phys,_,v,call,guarded,_⟩
  exact ⟨v,⟨p.physical.trans phys,p.guarded.trans guarded,
    (v.guardsFrom cut).mono fun _ hp => .inr hp,
    fun u diff => (p.fds u diff).trans (call.peerFds u diff),p.queue.trans call.queueFrame⟩,
    atImage call ne cut.resources.tables v.resources.tables old⟩

theorem Exclusive.execBody {Q : Resume.Post} (old : Exclusive a q)
    (p : ExecProgress w e sig b k i j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i) (other : i ≠ 0)
    (plan : Resume.PlanCost e sig (ExecBodyStep w e sig b i) n j a
      (fun t d => Q t d ∧ Frame ExecLoadQueueBytes a.cpu.external d.cpu.external)) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j a
      (fun l f => (Q l f ∧ Exclusive f q) ∧ ExecProgress w e sig b k i l f) := by
  apply p.body (Q := fun l f => Q l f ∧ Exclusive f q) entry other
  apply plan.history.weaken
  rintro t y ⟨path,_,out,queue⟩
  have files : Frame Registry.fileBytes a.cpu.external y.cpu.external :=
    path.fold (fun _ z => Frame Registry.fileBytes a.cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ prev _ hit =>
        prev.trans ((ExecBodyStep.kept entry.here.boot.1 hit).mono fun _ hp => .inr hp)
  exact ⟨⟨out,(PreservedTables.files (x := a) (y := y) files).2 q old⟩,queue⟩

end Kernel.Proofs.Direct.ChildCreate
