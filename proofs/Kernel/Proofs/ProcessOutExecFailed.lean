import Kernel.Proofs.ProcessOutExecUnwind
import Kernel.Proofs.AssemblyExecFailure

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open SlotModel (kernelHandler)
open SlotModel.FaultDispatch (cleanupCost)
open SlotModel.ProcessRun (releaseCost)
open SlotModel.ProcessRun.Family
open Assembly.Slice (ExitedStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f z : PlatformState} {k j n l t : Nat} {ip : Addr} {o : StepObs}

theorem failedCleanup (release : ProcRelease) (cleanup : Cleanup) (v : ExecFailed w e sig b i j a l f)
    (cut : CommitInput w e sig b k i ip j a) :
    Resume.PlanCost e sig (WithUpdate (ExecCleanupTickS w e sig f i))
      (releaseCost (view f) i 0x123fe70 + cleanupCost f.cpu.external i i) l f
      (ExecOrphan w e sig i l f) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have he := here.boot.2.1
  have rel := release (k := l) (sig := sig)
    (ad := 0x123fe70) (ret := 0x201c48) he (SlotModel.Trap.Selected.ofSlot v.selected)
    v.start.pc v.start.sp v.start.arg execExitStack v.start.ret
    (v.faultResourcesFrom cut) (v.currentFrom cut) v.resources.tables
  refine (rel.map (Q := WithUpdate (ExecCleanupTickS w e sig f i)) fun _ _ _ _ _ h =>
    ⟨.inl h.1,h.2⟩).bind (m := cleanupCost f.cpu.external i i) ?_
  rintro u c ⟨visit,retains,span,sub⟩
  have clean := orphanTrace cleanup (k := l) (sig := sig) visit he
    execExitStack v.selected.image (visit.entry.cr3.trans (v.rootFrom cut))
  apply (clean.map (Q := WithUpdate (ExecCleanupTickS w e sig f i)) fun _ _ _ _ _ h => ⟨.inr h.1,inodeUpdate h.2⟩).weaken
  rintro t z ⟨path,ticks,time,out⟩
  exact ⟨path,out,u,c,visit,retains,span,sub,ticks,time⟩

theorem failedReturn (h : ExecOrphan w e sig i l f t z)
    (v : ExecFailed w e sig b i j a l f) (hb : Booted pin w e b)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    Resume.PlanCost e sig (WithUpdate (ExecReturnTick w e sig))
      (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 26) t z (ExecReturned w e sig i f t z) := by
  refine ((h.scanPlanS v hb cut).map (Q := WithUpdate (ExecReturnTick w e sig)) fun _ _ _ _ _ hit =>
    ⟨.inl hit.physical.logged,inodeUpdate (actionInodes hit.action.physical)⟩).bind (m := 26) ?_
  intro s u scan
  have code := restore scan h (words.keep v.reply)
  have plan := Avoid.followOther (i := s)
    Leaf.input
    (kernelHandler (sig := sig) hb.2.1) scan.ready scan.kernel code (.refl _)
  apply (plan.history.map (Q := WithUpdate (ExecReturnTick w e sig)) fun _ _ _ _ _ hit =>
    ⟨.inr (exitLeaf hit),metadata (hit.1.1.frame.mono fun _ hp => .inr hp)⟩).weaken
  rintro n d ⟨tail,len,ready,seg,keep,data,_,y,⟨sch,mem⟩,mt⟩
  have fr := mt.mem
  rw [mem] at fr
  refine ⟨⟨s,u,scan,tail.map (fun _ _ _ _ _ hit => exitLeaf hit),len,fr⟩,scan.kept.trans keep,scan.data.trans data,ready,seg,?_⟩
  exact ⟨mt.pc.trans sch.pc,by rw [mt.regs,sch.sp],by rw [mt.regs,sch.tf],
    (mt.mem.load (by direct_bounds)).trans sch.ret⟩

theorem failedStop (r : ExecReturned w e sig i f t z n d)
    (v : ExecFailed w e sig b i j a l f) (h : ExecOrphan w e sig i l f t z)
    (cut : CommitInput w e sig b k i ip j a)
    (span : Span e sig (ExecExitTick w e sig b f i) l f n d) :
    ExitedStop w e sig b k i n d := by
  obtain ⟨_,_,_,here,_,path,_⟩ := v.toExecKernelVisit.historyFrom cut
  have hb := here.boot
  have pre := path.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit => hit.1.step
  have post := span.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit =>
    (ExecExitTick.strong hit).1.1.1.step
  have edges := (here.inv.1.trans pre).trans post
  obtain ⟨cov,atD,_⟩ := span.traced v.state v.covered
  have len := span.fold (fun q _ => l ≤ q) (Nat.le_refl _)
    fun _ _ _ _ old _ _ => Nat.le_succ_of_le old
  obtain ⟨idx,le,user⟩ := v.seen
  obtain ⟨_,_,scan,_,_,fr⟩ := r.route
  have res := r.resources v h hb
  obtain ⟨common,reg,prior,image⟩ := r.commons v h hb res (fun live => ((SlotModel.FaultDispatch.exitLive h.entry scan.mem fr i).mp live).1 rfl)
  refine ⟨⟨hb,cov,atD,edges,⟨idx,Nat.le_trans le len,user⟩,r.ready,
    .inl ⟨.inl rfl,r.kernel⟩,r.kept.root.trans h.entry.root,
    RunGuardCold.exitRestoreRoot execExitStack h.entry (scan.mem.trans fr),
    SlotModel.FaultDispatch.exitOwnerNone execExitStack h.entry scan.mem fr (v.ownsFrom cut),
    (fun _ no => nomatch no),h.entry.machine.system.transfer r.kept.regs,image,?_,
    (h.entry.data.trans r.data).ordinary v.data,prior,(fun _ no => nomatch no),reg,common,res,
    SlotModel.FaultDispatch.exitPeers execExitStack h.entry scan.mem fr (cut.others (.ofHeader v.header))⟩,
    r.schedule,fun hl => ((SlotModel.FaultDispatch.exitLive h.entry scan.mem fr i).mp hl).1 rfl⟩
  rw [r.data.debugctl]
  exact h.entry.machine.off

theorem failedPlan (release : ProcRelease) (cleanup : Cleanup)
    (v : ExecFailed w e sig b i j a l f) (cut : CommitInput w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (WithUpdate (ExecExitTick w e sig b f i)) cost l f
      (ExitedStop w e sig b k i) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have first := (failedCleanup release cleanup v cut).map
    (Q := WithUpdate (ExecExitTick w e sig b f i))
    fun _ _ _ _ edge hit => ⟨.inl (hit.1.old edge),hit.2⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable first.history
    (S := ExitedStop w e sig b k i) fun post => by
      obtain ⟨path,_,h⟩ := post
      have last := (failedReturn h v here.boot cut words).map
        (Q := WithUpdate (ExecExitTick w e sig b f i))
        fun _ _ _ _ _ hit => ⟨.inr hit.1,hit.2⟩
      exact ⟨_,last.history.weaken fun out => failedStop out.2.2 v h cut
        ((path.trans out.1).map fun _ _ _ _ _ hit => hit.1)⟩
  exact ⟨_,plan⟩

end Kernel.Proofs.Direct.ProcessOutside.Exec
