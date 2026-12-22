import Kernel.Proofs.ProcessExecCommitTail
import Kernel.Proofs.ProcessExecCommitRelease
import Kernel.Proofs.ProcessExecCommitScan
import Kernel.Proofs.FamilyExecSlotCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open SlotModel.FaultDispatch (CleanupStep cleanupCost)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick Tick)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c f : PlatformState} {k l j u : Nat} {ip : Addr}
  {P : Ram → Prop} {K : Addr → Prop}

theorem afterRelease (cleanup : CleanupWith K)
    (h : SlotModel.ReleaseVisit w e sig i i 0x123fe70 0x201c48 l f u c)
    (v : ExecFailed w e sig b i j a l f) (cut : CommitInput w e sig b k i ip j a)
    (he : EnvValid c6iMetalLayout e) :
    Ordinary.Cost e sig (WithBytes K (CleanupEvent w e sig)) (cleanupCost f.cpu.external i i) u c
      (fun t z => Span e sig (CleanupStep w e sig) l f t z ∧ Span e sig (Tick w e sig) u c t z ∧
        u + cleanupCost f.cpu.external i i ≤ t ∧
        SlotModel.ProcessRun.OrphanEntry w e i 0x123fe70 0x201c48 f z) := by
  have plan := cleanup (k := u) (sig := sig) he h.entry.selected h.entry.pc h.entry.sp
    execExitStack h.entry.regs.proc h.entry.regs.idx h.entry.paging h.current
    (fun _ => h.entry.cr3.trans (v.rootFrom cut))
  apply Resume.PlanCost.weaken (Resume.PlanCost.history (Resume.PlanCost.recount plan h.entry.cost))
  rintro t z ⟨path,len,out⟩
  have reset := path.map (Q := CleanupStep w e sig) fun _ _ _ _ edge tick =>
    (tick.1.1.clean (model := b) edge).1.1
  exact ⟨h.steps.trans reset,path.map
    (fun _ _ _ _ edge tick => CleanTick.tick (tick.1.1.clean (model := b) edge)),
    len,h.entry.active execExitStack v.selected.image h.steps reset out⟩

theorem failedRoute (move : Transfer P) (pass : Passive P K) (cleanup : CleanupWith K)
    (v : ExecFailed w e sig b i j a l f) (cut : CommitInput w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) : Route P w e sig b i l f := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hb := here.boot
  have rel := Kernel.Proofs.ExecCommitSweep.Kernel.Proofs.Direct.SlotModel.ProcessRun.releaseTrace
    (k := l) (sig := sig) (ad := 0x123fe70) (ret := 0x201c48) hb.2.1
    (SlotModel.Trap.Selected.ofSlot v.selected) v.start.pc v.start.sp v.start.arg execExitStack
    v.start.ret (v.faultResourcesFrom cut) (v.currentFrom cut)
  refine routeBind rel (fun _ hit => hit.control.1.1.1.1.priv.1) ?_
  rintro u c _ ⟨visit,retains,span,sub⟩
  refine ⟨move.release hb.1 visit,?_⟩
  have clean := afterRelease cleanup visit v cut hb.2.1
  refine routeBind clean (fun edge hit =>
    (RunGuardCold.cleanGuarded hb.1 (hit.1.clean (model := b) edge)).priv) ?_
  rintro t z events ⟨path,ticks,time,out⟩
  have orphan : ExecOrphan w e sig i l f t z :=
    ⟨path,out,u,c,visit,retains,span,sub,ticks,time⟩
  have pre : Span e sig (ExecCleanupTick w e sig b f i) l f t z :=
    (span.map (Q := ExecCleanupTick w e sig b f i) (fun _ _ _ _ _ hit => .inl hit)).trans
      (events.map fun _ _ _ _ edge hit => .inr (hit.1.clean edge))
  refine ⟨cleanupMove pass hb.1 events,?_⟩
  refine routeBind (scanPlan orphan v hb cut) (fun _ hit => hit.detail.kernel.priv.1) ?_
  intro s y log scan
  exact ⟨scanMove move hb.1 log,exitRoute move v cut words orphan scan pre⟩

theorem runFrom (move : Transfer P) (pass : Passive P K) (load : LoadWith K)
    (context : ContextWith K) (cleanup : CleanupWith K) : Run P := by
  intro w e sig b k i ip j a n cut other src ordinary words
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hb := here.boot
  have first := Kernel.Proofs.ExecCommitSweep.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.CommitInput.imageRouteS
    cut other src ordinary
  refine routeBind first (fun _ hit => (ExecImageTick.guarded hb.1 (ExecImageTickS.old hit)).priv) ?_
  rintro l c _ ⟨image,call⟩
  obtain ⟨_,read⟩ := load image cut hb
  refine ⟨move.sweep hb.1 call image,?_⟩
  refine routeBind read (fun edge hit => (ExecBodyStep.checks hb.1 edge hit.1).2.priv) ?_
  rintro t d span ⟨out,_⟩
  refine ⟨bodyMove pass hb.1 span,?_⟩
  rcases out with mapped | failed
  · obtain ⟨_,restore⟩ := context mapped cut
    refine routeBind restore (fun edge hit => (ExecBodyStep.checks hb.1 edge hit.1).2.priv) ?_
    rintro q y steps ⟨⟨_,_,vec,written⟩,_⟩
    exact ⟨bodyMove pass hb.1 steps,imageRoute move written vec cut words⟩
  · exact failedRoute move pass cleanup failed cut words

theorem commitStages : CommitStages := by
  intro load context cleanup image release
  apply commitOfRoute
  intro initial
  have move : Transfer (Preserved initial) := by
    constructor
    · intro m n keep pool old
      refine old.trans ⟨Survive.of_frame (keep.mono ?_),pool⟩
      intro p hp
      unfold Window at hp
      exact .inl (.inl (.inr ⟨hp.1,by omega⟩))
    · intro w e sig b k i j a n l c hw call visit old
      obtain ⟨files,pool⟩ := image hw call visit
      exact old.trans ⟨files,pool⟩
    · intro w e sig j a l c i hw visit old
      obtain ⟨files,pool⟩ := release hw execExitStack visit
      exact old.trans ⟨files,pool⟩
  intro w e sig b k i ip j a num cut other src ne words
  exact runFrom (K := Window 0x222ae0 0x206800) move
    (fun _ fr pool old => old.trans ⟨Survive.of_frame fr,pool⟩)
    load context cleanup cut other src ne words

theorem scheduleStages : ScheduleStages := by
  intro load context cleanup P move
  exact scheduleOfRoute move (runFrom move (passiveMetadata move) load context cleanup)

end Kernel.Proofs.Direct.ProcessFiles.Exec
