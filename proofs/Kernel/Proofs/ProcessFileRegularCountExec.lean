import Kernel.Proofs.ProcessFileRegularCountExit
import Kernel.Proofs.ProcessFileRegularCountImage
import Kernel.Proofs.ProcessFileRegularCountValidate
import Kernel.Proofs.ProcessFileRegularScheduler
import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessOutExecContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a d f : PlatformState} {k j n l t : Nat} {ip : Addr}

private def kernelStep : Check := fun _ x _ _ => x.cpu.CPL = 0

private def atScheduler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) : Resume.Post := fun r x =>
  both x.cpu.external ∧ (Assembly.Slice.ExecFreshReady w e sig b i r x ∨
    Assembly.Slice.ExitedStop w e sig b k i r x)

private theorem successBoth (v : ExecCommitted w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitInput w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) (old : both f.cpu.external) :
    Resume.PrefixPlan e sig kernelStep l f (atScheduler w e sig b k i) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have plan := v.toExecRestoring.toExecKernelVisit.finishLeafPlanS here.boot
    (v.successFrom vec cut words) fun post mt => by
      have mem := execRaxActual post.2 mt
      exact ⟨mem.frame.mono (fun _ => .inl),mem.breaks⟩
  apply (plan.toPrefix.map (Q := kernelStep) fun _ _ _ _ _ s => s.1.1.kernel.priv.1).weaken
  rintro r x ⟨next,z,⟨sch,eq⟩,mt⟩
  have mem := execRaxActual eq mt
  have state : ExecRestoring w e sig b i j a d.cpu.external r x :=
    ⟨next,mem.context v.context,mem.unowned v.unowned,v.frame.trans mem.frame⟩
  exact ⟨restoreBoth mem.frame old,
    .inl (state.freshFrom vec cut (Exec.actualSchedule sch mt)).toExecFreshReady⟩

private theorem failureBoth (v : ExecFailed w e sig b i j a l f)
    (cut : CommitInput w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) (old : both f.cpu.external) :
    Resume.PrefixPlan e sig kernelStep l f (atScheduler w e sig b k i) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hb := here.boot
  apply ((v.cleanupPlanS cut).history.toPrefix.map (Q := kernelStep)
    fun _ _ _ _ edge hit => (hit.checks (b := b) hb.1 edge).2.priv).bind
  rintro q z ⟨path,_,orphan⟩
  have last := orphan.returnPlan v hb words
  apply (last.history.toPrefix.map (Q := kernelStep) fun _ _ _ _ _ hit =>
    hit.elim (fun scan => scan.1.kernel.priv.1) (fun leaf => leaf.1.1.kernel.priv.1)).weaken
  rintro r x ⟨tail,_,back⟩
  have steps := path.map (Q := ExecExitTick w e sig b f i) fun _ _ _ _ edge h => .inl (h.old edge)
  have stop := back.exitedFrom v orphan cut (steps.trans (tail.map fun _ _ _ _ _ h => .inr h))
  obtain ⟨_,_,scan,_,_,fr⟩ := back.route
  obtain ⟨_,entry,clean⟩ := orphan.entry.cleanup
  exact ⟨cleanupBoth execExitStack entry clean (scan.mem.trans fr)
    (runActive (v.runnableFrom cut)) old,.inr stop⟩

private theorem commitBoth (cut : CommitInput w e sig b k i ip j a)
    (other : i ≠ 0) (src : SlotModel.ProcessRun.ExecPre.InodeSource a.cpu.external n)
    (ordinary : n ≠ 2) (words : ExecReplyWords i a.cpu.external) (old : both a.cpu.external) :
    Resume.PrefixPlan e sig kernelStep j a (atScheduler w e sig b k i) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hb := here.boot
  apply ((cut.imageRouteS other src ordinary).toPrefix.map (Q := kernelStep)
    fun _ _ _ _ _ hit => (ExecImageTick.guarded hb.1 (ExecImageTickS.old hit)).priv).bind
  rintro l c ⟨image,call⟩
  have start := imageBoth call old
  obtain ⟨_,load⟩ := ProcessOutside.Exec.loadMeta image cut hb
  apply (load.history.toPrefix.map (Q := kernelStep)
    fun _ _ _ _ edge hit => (ExecBodyStep.checks hb.1 edge hit.1.1).2.priv).bind
  rintro t d ⟨path,_,out,_⟩
  have read := path.map (Q := Exec.WithBytes FsRun.Metadata (ExecBodyStep w e sig b i))
    fun _ _ _ _ _ hit => hit.1
  rcases out with mapped | failed
  · have loaded := loadBoth hb.1 image read mapped.header start
    obtain ⟨_,context⟩ := ProcessOutside.Exec.contextMeta mapped cut
    apply (context.history.toPrefix.map (Q := kernelStep)
      fun _ _ _ _ edge hit => (ExecBodyStep.checks hb.1 edge hit.1.1).2.priv).bind
    rintro q y ⟨steps,_,⟨_,_,vec,written⟩,_⟩
    have done := contextBoth hb.1 mapped (steps.map fun _ _ _ _ _ hit => hit.1) vec written loaded
    exact successBoth written vec cut words done
  exact failureBoth failed cut words (loadBoth hb.1 image read failed.header start)

theorem scheduleBoth : Exec.ToSchedule both := by
  rintro w e sig b j i n ip l m a _ _ _ jm ⟨cut,_,other,⟨num,src,ne⟩,words,_⟩ _ next le old
  obtain ⟨r,x,path,hi,kept,stop⟩ := KeyHandoff.before_user
    (commitBoth cut other src ne words old) cut.state cut.covered (fun h => h) le next.user
  have lo := path.fold (fun u _ => j < u) jm fun _ _ _ _ h _ _ => Nat.lt_succ_of_lt h
  exact ⟨r,x,lo,hi,(path.traced cut.state cut.covered).2.1,kept,stop⟩

theorem execBoth (run : Continuations both) : CallRow both (fun nr => nr = 23) := by
  apply execBothOf run.answer
  apply Exec.afterCommit scheduleBoth run.fresh
  intro w e sig b j i r x l ent stop cov next lo hi old
  exact run.exit ent stop.1 stop.2.1 cov next lo hi old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
