import Kernel.Proofs.ProcessFilePoolFaultFrames
import Kernel.Proofs.ProcessFilePoolExecRow
import Kernel.Proofs.ProcessSwitchExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Fault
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
open UserFault (Hardware)
open UserMap (cr3Addr)
open ProcessOutside.Release.Live (ExitRelease Put)
open ProcessOutside.Exec (Cleanup orphanTrace)
open ProcessSwitch (byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {k l t : Nat} {i : Fin 16} {v : Int} {hv : Hardware v}

theorem pick (release : ExitRelease) (put : Put) (cleanup : Cleanup) (peer : i ≠ 1)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (exit : TrapExit w e sig b k x y i v hv l d)
    (tables : FsRun.RuntimeTables w d.cpu.external)
    (pre : Span e sig (CheckedTick w e sig b) (k+1) y l d)
    (bound : k+1+SlotModel.FaultDispatch.cost v hv ≤ l)
    (files : TrapFiles w e sig k y l d) (le : l ≤ t) (user : (traceWith e sig b t).cpu.CPL = 3) :
    ∃ m r z, l ≤ r ∧ r ≤ t ∧ Surviving (traceWith e sig b) l r ∧
      FaultPick w e sig b k x y i m r z ∧ PickHistory w e sig b k y i r z := by
  obtain ⟨pc,sp,arg,_,fetch,_⟩ := exit.proc.args
  have res := src.faultResources
  have plan := releasePathAlong (k := l) (sig := sig) (ad := 0x123ff00) (ret := 0x200d7d)
    release put peer p.boot.2.1 exit.proc.selected pc sp arg ⟨by decide,by decide⟩ fetch
    (exit.proc.entry res).call.resources exit.proc.owner.current
  obtain ⟨j,c,lenJ,hiJ,rel,actC,visit,live,kept,span,used⟩ :=
    byUser plan (fun h => h.control.1.1.1.1.priv.1) exit.actual exit.covered le user
  have field : memLoad c.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i :=
    (visit.entry.cr3.trans exit.proc.cr3Field).trans src.peers.active.root
  have stack : SlotModel.FaultDispatch.ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have clean := orphanTrace cleanup visit p.boot.2.1 stack exit.proc.selected.image field
  have atJ := (rel.traced exit.actual exit.covered).1
  obtain ⟨r,a,jr,hiR,unmap,actA,path,ticks,len,entry⟩ :=
    ProcessSwitch.beforeUser clean (fun hit => cleanupKernelEnd hit.1) actC atJ
      visit.entry.selected.ready.core.priv hiJ user
  have orphan : AtOrphan w e sig k x y i v hv l d r a :=
    ⟨exit.proc.first,exit.proc.entry res,path,entry⟩
  have reg := CleanupStep.registration path exit.registered p.boot
  have atR := (path.traced exit.actual exit.covered).1
  have scan := trapScanOccupied (sig := sig) (t := r) orphan.out
    (.inl exit.proc.owner.runnable) p.boot.2.1
  obtain ⟨n,u,lo2,hiN,scanned,actU,machine,cache,root,pcU,spU,mem⟩ :=
    byUser scan (fun hit => hit.physical.logged.1.1.1.priv.1) actA atR (Nat.le_of_lt hiR) user
  have scanSpan := scanned.map (Q := TrapScanStep w e sig) fun _ _ _ _ _ step => step.physical.logged
  have cpath := scanSpan.map (Q := CleanupStep w e sig) fun _ _ _ _ _ hit => TrapScanStep.cleanup hit
  have pop := reschedule orphan p.boot.2.1 cpath machine cache root pcU spU mem
  have atN := (scanned.traced actA atR).1
  obtain ⟨q,z,lo3,hiQ,tail,actZ,result⟩ := byUser pop
    (fun hit => hit.1.1.1.1.1.priv.1) actU atN hiN user
  have post1C : Span e sig (CheckedTick w e sig b) l d r a :=
    (rel.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
      (hit.checks (b := b) p.boot.1).1.1.1).trans
        (unmap.map fun _ _ _ _ edge hit =>
          ((ExitReapTick.unmap hit.1).checks (b := b) p.boot.1 edge).1.1.1)
  have scanC : Span e sig (CheckedTick w e sig b) r a n u :=
    scanSpan.map fun _ _ _ _ _ hit => dispatchCheckedTick hit.1.1.1 hit.1.1.2
  have post3 := tail.map (Q := ProtectedFiles w e sig) fun _ _ _ _ _ h => h.1
  have tailC : Span e sig (CheckedTick w e sig b) n u q z :=
    post3.map fun _ _ _ _ _ hit => SlotModel.FaultDispatch.ProtectedControl.checked hit.1
  have checked := ((pre.trans post1C).trans scanC).trans tailC
  have cov := (checked.traced p.atIndex p.covered).1

  obtain ⟨rows,along⟩ := live exit.actual exit.covered
  have balance : FsRun.Balanced (traceWith e sig b j).cpu.external := by
    rw [actC]
    exact (CleanupTables.visit stack visit tables).balanced
  have released := Surviving.ofRelease (rows.descriptions (by omega) balance) (generations along)
  have cleanKeep : Keeps (traceWith e sig b) j r := by
    obtain ⟨_,_,steps⟩ := unmap.traced actC atJ
    exact keepsOfFrames fun s lo hi => Image.joinFrames
      (((steps s lo hi).1.frame p.boot.1).mono fun _ hp => .inl (.inr hp)) (steps s lo hi).2
  have scanKeep : Keeps (traceWith e sig b) r n := by
    obtain ⟨_,_,steps⟩ := scanned.traced actA atR
    exact keepsOfFrames fun s lo hi => Image.orphanFrame (steps s lo hi).physical.action
      (steps s lo hi).physical.logged.1.2.2.1
  have popKeep : Keeps (traceWith e sig b) n q := by
    obtain ⟨_,_,steps⟩ := tail.traced actU atN
    exact keepsOfFrames fun s lo hi => (steps s lo hi).2
  have rest : WhileLive (traceWith e sig b) j q := fun _ =>
    Keeps.trans cleanKeep (Keeps.trans scanKeep popKeep (by omega)) (by omega)
  have survived := Surviving.trans (by omega) (by omega) released rest.surviving
  obtain ⟨j₁,c₁,land,disp⟩ := files
  let work := 2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 a.cpu.external + 5)
  refine ⟨SlotModel.FaultDispatch.cost v hv + releaseCost (view d) i 0x123ff00 +
    cleanupCost d.cpu.external i i + (work+11),q,z,by omega,hiQ,survived,
    ⟨⟨v,hv,l,d,j,c,r,a,n,u,work,exit,visit,len,orphan,by unfold work; omega,lo2,lo3,result,rfl⟩,
      checked,?_,scanFirst.none (result.current.trans orphan.out.slot),orphan.schedulerLive result,
      CleanupStep.registration result.path reg p.boot,cov,actZ,
      p.inv.1.trans (checked.map fun _ _ _ _ _ step => step.1.step)⟩,
    j₁,c₁,l,d,j,c,r,a,n,u,exit.actual,exit.covered,land,disp,kept,span,used,ticks,scanSpan,post3,
    fun _ ne f => visit.others stack ne f⟩
  unfold work
  omega

end Kernel.Proofs.Direct.ProcessFilePool.Fault
