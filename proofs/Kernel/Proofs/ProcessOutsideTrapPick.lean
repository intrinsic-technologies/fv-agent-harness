import Kernel.Proofs.ProcessOutsideTrapIngress
import Kernel.Proofs.ProcessOutsideTrapReturn
import Kernel.Proofs.ProcessOutExecOrphan
import Kernel.Proofs.ProcessOutSchedulePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fault
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick)
open SlotModel.FaultDispatch (AtOrphan CleanupStep cleanupCost ProtectedFiles dispatchCheckedTick)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.ProcessRun (releaseCost)
open SlotModel.Schedule (scanFirst)
open ScheduleProof (throughPlan inodeUpdate)
open UserFault (Hardware)
open UserMap (cr3Addr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {k l t : Nat} {i : Fin 16} {v : Int} {hv : Hardware v}

theorem pick (release : ProcRelease) (cleanup : Exec.Cleanup)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (exit : TrapExit w e sig b k x y i v hv l d)
    (tables : FsRun.RuntimeTables w d.cpu.external)
    (pre : Span e sig (CheckedTick w e sig b) (k+1) y l d)
    (bound : k+1+SlotModel.FaultDispatch.cost v hv ≤ l)
    (files : TrapFiles w e sig k y l d) (lt : l < t) :
    Between (traceWith e sig b) l t ∨
      ∃ m r z, r < t ∧ Between (traceWith e sig b) l r ∧
        FaultPick w e sig b k x y i m r z ∧ PickHistory w e sig b k y i r z := by
  obtain ⟨pc,sp,arg,_,fetch,_⟩ := exit.proc.args
  have res := src.faultResources
  have plan := release (k := l) (sig := sig) (ad := 0x123ff00) (ret := 0x200d7d)
    p.boot.2.1 exit.proc.selected pc sp arg ⟨by decide,by decide⟩ fetch
    (exit.proc.entry res).call.resources exit.proc.owner.current tables
  rcases throughPlan plan (fun _ h => h.2) exit.actual exit.covered (Nat.le_of_lt lt) with
    early | ⟨j,c,lenJ,hiJ,left,rel,actC,visit,kept,span,used⟩
  · exact .inl early
  have field : memLoad c.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i :=
    (visit.entry.cr3.trans exit.proc.cr3Field).trans src.peers.active.root
  have clean := Exec.orphanTrace cleanup visit p.boot.2.1 ⟨by decide,by decide⟩
    exit.proc.selected.image field
  rcases throughPlan clean (fun _ hit => inodeUpdate hit.2) actC
      (rel.traced exit.actual exit.covered).1 (Nat.le_of_lt hiJ) with
    early | ⟨r,a,_,hiR,throughClean,unmap,actA,path,ticks,len,entry⟩
  · exact .inl (left.trans early)
  have untilA := left.trans throughClean
  have orphan : AtOrphan w e sig k x y i v hv l d r a :=
    ⟨exit.proc.first,exit.proc.entry res,path,entry⟩
  have reg := CleanupStep.registration path exit.registered p.boot
  have atR := (path.traced exit.actual exit.covered).1
  have scan := trapScanOccupied (sig := sig) (t := r) orphan.out
    (.inl exit.proc.owner.runnable) p.boot.2.1
  rcases throughPlan scan (fun _ hit => inodeUpdate (Exec.actionInodes hit.action.physical))
      actA atR (Nat.le_of_lt hiR) with early | ⟨n,u,lo2,hiN,scannedTo,scanned,actU,machine,cache,root,pcU,spU,mem⟩
  · exact .inl (untilA.trans early)
  have untilU := untilA.trans scannedTo
  have scanSpan := scanned.map (Q := TrapScanStep w e sig) fun _ _ _ _ _ step => step.physical.logged
  have cpath := scanSpan.map (Q := CleanupStep w e sig) fun _ _ _ _ _ hit => TrapScanStep.cleanup hit
  have pop := reschedule orphan p.boot.2.1 cpath machine cache root pcU spU mem
  rcases throughPlan pop (fun _ hit => hit.2) actU (scanned.traced actA atR).1 (Nat.le_of_lt hiN) with
    early | ⟨q,z,lo3,hiQ,back,tail,actZ,result⟩
  · exact .inl (untilU.trans early)
  have post1 := (rel.map (Q := TrapReapEvent w e sig d i)
    fun _ _ _ _ _ h => .release h.1).trans (unmap.map fun _ _ _ _ _ h => .unmap h.1)
  have post1C : Span e sig (CheckedTick w e sig b) l d r a :=
    post1.map fun _ _ _ _ edge hit => ((FaultTick.reject (b := b) (hit.toTick edge)).strong edge).1.1
  have scanC : Span e sig (CheckedTick w e sig b) r a n u :=
    scanSpan.map fun _ _ _ _ _ hit => dispatchCheckedTick hit.1.1.1 hit.1.1.2
  have post3 := tail.map (Q := ProtectedFiles w e sig) fun _ _ _ _ _ h => h.1
  have tailC : Span e sig (CheckedTick w e sig b) n u q z :=
    post3.map fun _ _ _ _ _ hit => SlotModel.FaultDispatch.ProtectedControl.checked hit.1
  have checked := ((pre.trans post1C).trans scanC).trans tailC
  have cov := (checked.traced p.atIndex p.covered).1
  obtain ⟨j₁,c₁,land,disp⟩ := files
  let work := 2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 a.cpu.external + 5)
  refine .inr ⟨SlotModel.FaultDispatch.cost v hv + releaseCost (view d) i 0x123ff00 +
    cleanupCost d.cpu.external i i + (work+11),q,z,hiQ,untilU.trans back,
    ⟨⟨v,hv,l,d,j,c,r,a,n,u,work,exit,visit,len,orphan,by unfold work; omega,lo2,lo3,result,rfl⟩,
      checked,?_,scanFirst.none (result.current.trans orphan.out.slot),orphan.schedulerLive result,
      CleanupStep.registration result.path reg p.boot,cov,actZ,
      p.inv.1.trans (checked.map fun _ _ _ _ _ step => step.1.step)⟩,
    j₁,c₁,l,d,j,c,r,a,n,u,exit.actual,exit.covered,land,disp,kept,span,used,ticks,scanSpan,post3,
    fun _ ne f => visit.others ⟨by decide,by decide⟩ ne f⟩
  unfold work
  omega

end Kernel.Proofs.Direct.ProcessOutside.Fault
