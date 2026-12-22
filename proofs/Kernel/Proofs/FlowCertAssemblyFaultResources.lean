import Kernel.Proofs.AssemblySliceFaultDecision
import Kernel.Proofs.RoleLoaderCleanupKeep
import Kernel.Proofs.NicAdminCleanupTables
import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.FlowCertAssemblyResourceVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser UserResources)
open SlotModel.FaultDispatch (CleanupStep ExitStack)
open SlotModel.Schedule (resourceCleanup)
open SlotModel.DwordCompare.Write (layoutByte)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

theorem FaultPick.resources {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y z : PlatformState} {k cost t : Nat} {i : Fin 16} {o : StepObs}
    (pick : FaultPick w e sig b k x y i cost t z)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (tr : UserRun.Transition w e sig b k x i y o)
    (log : UserRun.UserEdge w e sig b i k x y o) : UserResources w z := by
  obtain ⟨_,_,_,d,_,_,_,a,_,u,_,ex,_,_,orphan,_,_,_,out,_⟩ := pick.history
  have old := src.resources
  have first : Frame layoutByte x.cpu.external y.cpu.external :=
    log.frame.mono fun _ hp => hp.userStable i
  have landed : SlotModel.DwordCompare.Write.Resources y.cpu.external := by
    refine ⟨old.io.layout.frame (first.mono fun _ => .inl),
      old.io.data.frame (first.mono fun _ => .inr),?_,ex.proc.land.trap.memory.slots⟩
    intro q hq
    change (peek y.cpu.external q).isSome = true
    rw [log.frame q (.inr (.inr (.inr (.inl hq))))]
    exact old.io.pool q hq
  have before : Frame FsRun.Records x.cpu.external d.cpu.external := orphan.entry.records
  have io : SlotModel.DwordCompare.Write.Resources d.cpu.external := by
    refine landed.keep (fun q hp => (before q hp.records).trans (first q hp).symm) ?_
    intro q _ present
    exact orphan.entry.kernel.fold (fun _ s => (peek s.cpu.external q).isSome) present
      fun _ _ _ _ prev edge step => SlotModel.HighCert.replayPresent edge step.replays q prev
  have dma := orphan.entry.kernel.fold (fun _ s => FlowCert.DmaBacked s.cpu.external)
    (log.dma tr.edge old.dma)
    (fun _ _ _ _ prev edge step => RunService.replay_aperture edge step.replays prev)
  have back := resourceCleanup p.boot.1 io dma (orphan.path.trans out.path)
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have pop : Frame Inputs u.cpu.external z.cpu.external :=
    out.sched.run.frame.mono fun _ => .inl
  have tables := CleanupTables.orphanReturn (z := a) (u := u) (d := z)
    out.mem pop out.sched.context.ready
    (CleanupTables.orphanEntry stack orphan.out (old.tables.frame before))
  have keep : CleanupKeep.Kept i x.cpu.external z.cpu.external :=
    ((before.mono fun _ hp => hp.records).trans (CleanupKeep.release stack orphan.out)).trans
      (CleanupKeep.orphan (z := a) (u := u) (d := z) out.mem pop)
  obtain ⟨root,cwd⟩ := CleanupKeep.transfer (x := x) (d := z) old.root old.cwd keep pick.live
  refine ⟨tables,back.1,root,back.2,cwd,?_⟩
  intro v live
  obtain ⟨ne,prior⟩ := (pick.live v).mp live
  exact (old.brk v prior).frame (keep.mono fun _ hp => .inr ⟨v,ne,.inr hp⟩)

theorem FaultDecision.resources {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y c : PlatformState} {k total l : Nat} {i : Fin 16} {o : StepObs}
    (h : FaultDecision w e sig b k x y i total l c)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (tr : UserRun.Transition w e sig b k x i y o)
    (log : UserRun.UserEdge w e sig b i k x y o) : UserResources w c := by
  obtain ⟨_,_,_,_,round,_,tail,_,exit⟩ := h.history
  obtain ⟨_,_,z,pick,_,scan,_,_,_,_,fr⟩ := round.history
  have res := pick.resources p src tr log
  have path := (scan.trans tail).map (Q := CleanupStep w e sig)
    (fun _ _ _ _ _ hit => CleanupStep.trap hit.1.1)
  have records : Frame FsRun.Records z.cpu.external c.cpu.external := by
    refine (fr.mono ?_).trans (exit.frame.mono fun _ hp => hp.input)
    intro q hq
    have := hq.2
    exact ⟨hq.input,by unfold Direct.Window; omega⟩
  exact res.keep (res.tables.frame records) (resourceCleanup p.boot.1 res.io res.dma path)
    (records.mono fun _ hp => hp.records)

end Kernel.Proofs.Direct.RunGuardCold
