import Kernel.Proofs.AssemblyExecFailure
import Kernel.Proofs.ProcessSwitchImageVmExecStep
import Kernel.Proofs.ProcessSwitchSurvivorReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep cleanupCost)
open Assembly.Slice (ExitedStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f z : PlatformState} {k j n l t : Nat} {ip : Addr} {o : StepObs}

theorem ExecReturned.exitOnCleanup (r : ExecReturned w e sig i f t z n d)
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
  obtain ⟨common,reg,prior,image⟩ := r.commons v h hb res (fun live => ((FaultDispatch.exitLive h.entry scan.mem fr i).mp live).1 rfl)
  refine ⟨⟨hb,cov,atD,edges,⟨idx,Nat.le_trans le len,user⟩,r.ready,
    .inl ⟨.inl rfl,r.kernel⟩,r.kept.root.trans h.entry.root,
    RunGuardCold.exitRestoreRoot execExitStack h.entry (scan.mem.trans fr),
    FaultDispatch.exitOwnerNone execExitStack h.entry scan.mem fr (v.ownsFrom cut),
    (fun _ no => nomatch no),h.entry.machine.system.transfer r.kept.regs,image,?_,
    (h.entry.data.trans r.data).ordinary v.data,prior,(fun _ no => nomatch no),reg,common,res,
    FaultDispatch.exitPeers execExitStack h.entry scan.mem fr (cut.others (.ofHeader v.header))⟩,
    r.schedule,fun hl => ((FaultDispatch.exitLive h.entry scan.mem fr i).mp hl).1 rfl⟩
  rw [r.data.debugctl]
  exact h.entry.machine.off

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

namespace Kernel.Proofs.Direct.ProcessSwitch.VmImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d f : PlatformState} {i : Fin 16} {j k l t : Nat} {ip : Addr} {o : StepObs}

def Cleanup : Prop :=
  ∀ {w e sig f i k c d o}, valid w → Edge e sig k c d o →
    ExecCleanupTickS w e sig f i k c d o → Tick k c d o

theorem returnTick (hw : valid w) (h : ExecReturnTick w e sig t c d o) : Tick t c d o := by
  rcases h with scan | leaf
  · exact .files scan.1.kernel.priv.1 scan.1.files
  exact (leafStep 0 hw leaf).tick

theorem failedPlan (cleanup : Cleanup) (v : ExecFailed w e sig b i j a l f)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (words : ExecReplyWords i a.cpu.external) (reads : Reads i (traceWith e sig b k) f) :
    Resume.Plan e sig Tick l f (Finish w e sig b k i) := by
  have clean := v.cleanupPlanS cut
  refine (clean.history.plan.map (Q := Tick) fun _ _ _ _ edge h => cleanup hb.1 edge h).bind ?_
  rintro t z ⟨path,_,orphan⟩
  have last := orphan.returnPlan v hb words
  refine (last.history.plan.map (Q := Tick) fun _ _ _ _ _ h => returnTick hb.1 h).weaken ?_
  rintro n d ⟨span,_,back⟩
  have steps := path.map (Q := ExecExitTick w e sig b f i) fun _ _ _ _ edge h => .inl (h.old edge)
  have stop := back.exitOnCleanup v orphan cut (steps.trans (span.map fun _ _ _ _ _ h => .inr h))
  refine ⟨approachExited stop.1 stop.2.1,?_,?_⟩
  · intro blocked
    exact stop.2.2 ((SlotModel.ProcessRun.Orphan.frame_live
      (c := d) (.refl _) i).mpr (.inr blocked))
  intro u ne alive
  obtain ⟨_,_,scan,tail,_,fr⟩ := back.route
  have peers := cut.survivors.trans (ExecSurvivors.ofHeader v.header)
  have prior := ((SlotModel.FaultDispatch.exitLive orphan.entry scan.mem fr u).mp alive).2
  have kept := (peers u ne).trans
    (SlotModel.FaultDispatch.exitSurvivorFrame execExitStack orphan.entry scan.mem fr ne prior)
  have scanK := scan.path.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ h => h.1.kernel
  have tailK := tail.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ h => h.1.1.kernel
  exact ⟨kept.mono fun _ hp => hp.survivor,(reads u ne).trans
    ((orphanReads orphan.entry execExitStack orphan.path ne).trans
      (kernelReads hb.1 (scanK.trans tailK)
        (SlotModel.ProcessRun.Orphan.final_tables (scan.mem.trans fr)) u)),
    kept.mono (fun _ hp => .inl (.inr (.inl hp))),emptyOwner stop.1.owner⟩

end Kernel.Proofs.Direct.ProcessSwitch.VmImage
