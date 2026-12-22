import Kernel.Proofs.RunGuardPhysicalFaultDecision
import Kernel.Proofs.RunGuardPhysicalTrapOccupied
import Kernel.Proofs.ProcessDescriptorsSweep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick)
open SlotModel
open SlotModel.ProcessRun (releaseCost releasedRam)
open SlotModel.FaultDispatch (Resources AtOrphan CleanupStep cleanupCost dispatchCheckedTick
  ProtectedFiles)
open SlotModel.FsRecovery.Close (UsedAt Retains)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.Schedule (scanFirst)
open UserFault (Hardware)
open UserMap (cr3Addr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {k l : Nat} {i : Fin 16} {v : Int} {hv : Hardware v}

theorem TrapExit.releaseOccupied (exit : TrapExit w e sig b k x y i v hv l d)
    (p : Here w e sig b (k+1) y) (res : Resources i x.cpu.external) :
    Resume.PlanCost e sig (TrapReapOccupied w e sig d i) (releaseCost (view d) i 0x123ff00) l d
      (fun j c => ReleaseVisit w e sig i i 0x123ff00 0x200d7d l d j c ∧
        memLoad c.cpu.external (cr3Addr i) 64 = memLoad x.cpu.external (cr3Addr i) 64 ∧
        Retains d.cpu.external c.cpu.external ∧
        Span e sig (ReleaseTick w e sig d i) l d j c ∧
        ∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view d) i 0x123ff00) q) := by
  obtain ⟨pc,sp,arg,_,fetch,_⟩ := exit.proc.args
  have plan := SlotModel.ProcessRun.releaseTrace (k := l) (sig := sig)
    (ad := 0x123ff00) (ret := 0x200d7d) p.boot.2.1 exit.proc.selected pc sp arg
    ⟨by decide,by decide⟩ fetch (exit.proc.entry res).call.resources exit.proc.owner.current
  apply (plan.map (Q := TrapReapOccupied w e sig d i) fun _ _ _ _ _ hit => TrapReapOccupied.release hit).weaken
  rintro j c ⟨visit,kept,span,used⟩
  exact ⟨visit,visit.entry.cr3.trans exit.proc.cr3Field,kept,span,used⟩

theorem TrapExit.orphanOccupied (exit : TrapExit w e sig b k x y i v hv l d)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (res : Resources i x.cpu.external) :
    Resume.PlanCost e sig (TrapReapOccupied w e sig d i)
      (releaseCost (view d) i 0x123ff00 + cleanupCost d.cpu.external i i) l d (fun n u =>
        ∃ j c, ReleaseVisit w e sig i i 0x123ff00 0x200d7d l d j c ∧
          memLoad c.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i ∧
          j + cleanupCost d.cpu.external i i ≤ n ∧ AtOrphan w e sig k x y i v hv l d n u ∧
          RunService.Registration e sig b n u ∧ CoveredPrefix e sig b n ∧ traceWith e sig b n = u ∧
          Retains d.cpu.external c.cpu.external ∧
          Span e sig (ReleaseTick w e sig d i) l d j c ∧
          (∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view d) i 0x123ff00) q) ∧
          Span e sig (SlotModel.FaultDispatch.PrepCleanup.Tick w e sig) j c n u) := by
  refine (exit.releaseOccupied p res).bind (m := cleanupCost d.cpu.external i i) ?_
  rintro j c ⟨release,root,kept,span,used⟩
  have field : memLoad c.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i :=
    root.trans src.peers.active.root
  have cleanup := SlotModel.FaultDispatch.PrepCleanup.Physical.orphanTrace release
    p.boot.2.1 ⟨by decide,by decide⟩ exit.proc.selected.image field
  apply (cleanup.map (Q := TrapReapOccupied w e sig d i) fun _ _ _ _ _ hit => TrapReapOccupied.unmap p.boot.1 hit).weaken
  rintro n u ⟨path,ticks,len,out⟩
  have h : AtOrphan w e sig k x y i v hv l d n u := ⟨exit.proc.first,exit.proc.entry res,path,out⟩
  obtain ⟨covered,state,_⟩ := path.traced exit.actual exit.covered
  exact ⟨j,c,release,field,len,h,CleanupStep.registration path exit.registered p.boot,
    covered,state,kept,span,used,ticks⟩

theorem TrapExit.pickOccupied (exit : TrapExit w e sig b k x y i v hv l d)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (res : Resources i x.cpu.external)
    (pre : Span e sig (CheckedTick w e sig b) (k+1) y l d)
    (bound : k+1 + SlotModel.FaultDispatch.cost v hv ≤ l) :
    ∃ m, Resume.PlanCost e sig (TrapReapOccupied w e sig d i)
      (releaseCost (view d) i 0x123ff00 + cleanupCost d.cpu.external i i + m) l d (fun t z =>
        FaultPick w e sig b k x y i (SlotModel.FaultDispatch.cost v hv +
          releaseCost (view d) i 0x123ff00 + cleanupCost d.cpu.external i i + m) t z ∧
        ∃ j c r a n u, Retains d.cpu.external c.cpu.external ∧
          Span e sig (ReleaseTick w e sig d i) l d j c ∧
          (∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view d) i 0x123ff00) q) ∧
          Span e sig (SlotModel.FaultDispatch.PrepCleanup.Tick w e sig) j c r a ∧
          Span e sig (TrapScanStep w e sig) r a n u ∧
          Span e sig (ProtectedFiles w e sig) n u t z ∧
          (∀ q : Fin 16, q ≠ i → ∀ f : Fin 32,
            ramReadU32 c.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f) =
              ramReadU32 d.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f))) := by
  apply Cost.bindIndexed (exit.orphanOccupied p src res).history
  rintro r a ⟨post1,lo1,j,c,release,_,len,orphan,reg,_,_,kept,span,used,ticks⟩
  have scan := trapScanOccupied (sig := sig) (t := r) orphan.out
    (.inl exit.proc.owner.runnable) p.boot.2.1
  refine ⟨(2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 a.cpu.external + 5)) + 11,?_⟩
  refine (scan.history.map (Q := TrapReapOccupied w e sig d i)
    fun _ _ _ _ _ hit => TrapReapOccupied.orphan hit).bind (m := 11) ?_
  rintro n u ⟨scanned,lo2,machine,cache,root,pc,sp,mem⟩
  have scanSpan := scanned.map (Q := TrapScanStep w e sig) fun _ _ _ _ _ step => step.physical.logged
  have cpath := scanSpan.map (Q := CleanupStep w e sig) fun _ _ _ _ _ hit => TrapScanStep.cleanup hit
  apply ((SlotModel.FaultDispatch.AtOrphan.rescheduleTrace orphan p.boot.2.1 cpath machine
    cache root pc sp mem).map (Q := TrapReapOccupied w e sig d i)
    fun _ _ _ _ _ hit => TrapReapOccupied.pop (SlotModel.FaultDispatch.ResumeTick.pop hit)).history.weaken
  rintro t z ⟨_,lo3,post3,result⟩
  have post1C : Span e sig (CheckedTick w e sig b) l d r a :=
    post1.map fun _ _ _ _ edge hit => ((FaultTick.reject (b := b) (hit.1.toTick edge)).strong edge).1.1
  have scanC : Span e sig (CheckedTick w e sig b) r a n u :=
    scanSpan.map fun _ _ _ _ _ hit => dispatchCheckedTick hit.1.1.1 hit.1.1.2
  have tailC : Span e sig (CheckedTick w e sig b) n u t z :=
    post3.map fun _ _ _ _ _ hit => SlotModel.FaultDispatch.ProtectedControl.checked hit.1
  have path := ((pre.trans post1C).trans scanC).trans tailC
  obtain ⟨cov,state,_⟩ := path.traced p.atIndex p.covered
  refine ⟨⟨⟨v,hv,l,d,j,c,r,a,n,u,2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 a.cpu.external + 5),
      exit,release,len,orphan,by omega,lo2,lo3,result,rfl⟩,path,?_,
      scanFirst.none (result.current.trans orphan.out.slot),orphan.schedulerLive result,
      CleanupStep.registration result.path reg p.boot,cov,state,
      p.inv.1.trans (path.map fun _ _ _ _ _ step => step.1.step)⟩,
    j,c,r,a,n,u,kept,span,used,ticks,scanSpan,post3,
    fun _ ne f => release.others ⟨by decide,by decide⟩ ne f⟩
  omega

end Kernel.Proofs.Direct.RunGuardCold
