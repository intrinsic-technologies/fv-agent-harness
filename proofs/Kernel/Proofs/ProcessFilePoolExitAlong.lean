import Kernel.Proofs.ProcessFilePoolExitCert
import Kernel.Proofs.ProcessFilePoolTrap
import Kernel.Proofs.ProcessOutExecReleaseAlong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open ProcessView.Files (Inode generation size)
open NetRun.DenialVisit (Widen)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open SlotModel.ProcessRun (releasedRam AtCleanup Released)
open RunGuardCold.ScanLog (TrapTick)
open ProcessFiles (inodeInput generation_read size_read)
open ProcessOutside.Release.Live (Needed area needed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {P : Addr → Prop} {Q : View → Prop} {k : Nat} {a b : PlatformState} {o : StepObs}

open ProcessOutside.Exec (liveInput liveNeeded cleanupPool)
open Direct.ProcessRun (entryAddr lm)
open SlotModel (ReleaseVisit)
open SlotModel.FaultDispatch (ExitStack Resources)
open SlotModel.ProcessRun (releaseCost)

private theorem project (tick : TrapTick (ProcessOutside.Release.Live.Kept P Q) w e sig k a b o) :
    TrapTick P w e sig k a b o := by
  obtain ⟨⟨⟨⟨⟨step,safe,fr⟩,ctrl⟩,mx⟩,skip⟩,rx,stores⟩ := tick
  exact ⟨⟨⟨⟨⟨step,safe,fr.mono fun _ hp => .inl hp⟩,ctrl⟩,mx⟩,skip⟩,rx,
    stores.imp_right fun h => h.mono fun _ hp => .inl hp⟩

theorem releasePathAlong (release : ProcessOutside.Release.Live.ExitRelease)
    (put : ProcessOutside.Release.Live.Put) :
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {b : PlatformState} {s i : Fin 16} {ad ret : Addr},
    i ≠ 1 → EnvValid c6iMetalLayout e → SlotModel.Trap.Selected w e s b →
    b.cpu.RIP = 0x200f70 → b.cpu.GPR[4] = ad+40#64 → b.cpu.GPR[7] = entryAddr i →
    ExitStack ad → memLoad b.cpu.external (ad+40) 64 = ret → Resources i b.cpu.external →
    ramReadU32 b.cpu.external lm.currentSlotAddr = s.val.toUInt32 →
    Resume.PlanCost e sig (RunGuardCold.ScanLog.TrapTick
      (Widen (ReleaseP (UsedAt (releasedRam (view b) i ad)))) w e sig)
      (releaseCost (view b) i ad) k b
      (fun j c => ReleaseVisit w e sig s i ad ret k b j c ∧
        (∀ {start}, traceWith e sig start k = b → CoveredPrefix e sig start k →
          ReleasePath (traceWith e sig start) k j ∧ ProcessOutside.Release.Along (traceWith e sig start) k j) ∧
        Retains b.cpu.external c.cpu.external ∧
        Span e sig (SlotModel.FaultDispatch.AvoidTrap.Step
          (ReleaseP (UsedAt (releasedRam (view b) i ad))) w e sig) k b j c ∧
        ∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view b) i ad) q) := by
  intro w e sig k b s i ad ret peer he sel pc sp arg ha fetch r cur
  let U := UsedAt (releasedRam (view b) i ad)
  let q : Sample := ⟨b.cpu.oracle,0⟩
  have cert := release (x := view b) (U := U) pc sp arg ha fetch r (fun _ h => h) put q
  have tracked := SlotModel.ProcessRun.Pool.procRelease (x := view b) (U := U) peer pc sp arg
    ha fetch r (fun _ h => h)
  have plan := TrapProof.selected (k := k) (sig := sig)
    (liveInput (P := Widen (ReleaseP U)) (Q := Released (view b) i ad ret)
      (Widen.input fun _ h => ReleaseP.input h))
    sel he cert tracked (.refl _) fun _ done => done.tables ha
  apply (plan.history.map (Q := TrapTick (Widen (ReleaseP U)) w e sig)
    (fun _ _ _ _ _ step => project step.1)).weaken
  rintro j c ⟨path,lo,sc,keep,data,cache,_,y,hy,mt⟩
  have history := path.map (Q := TrapTick (Widen (ReleaseP U)) w e sig)
    fun _ _ _ _ _ hit => project hit.1
  have out := AtCleanup.of_match sc keep data cache ha r.paging hy mt
  have frame : Frame Inputs y.ram c.cpu.external := mt.mem
  refine ⟨⟨history.map (fun _ _ _ _ _ hit => .trap hit.avoid.1.1.1),lo,out,out.current cur⟩,?_,
    (hy.retains ha).trans (Retains.ofFiles
      (frame.mono fun _ hp => Journal.kept_input (.inr hp))),
    history.map (fun _ _ _ _ _ hit => hit.avoid),?_⟩
  · intro start state covered
    obtain ⟨_,actual,ticks⟩ := path.traced state covered
    refine ⟨ReleaseStep.path (fun t lo hi => (ticks t lo hi).2),?_⟩
    intro u live t lower upper
    rw [actual] at live
    have final : Needed y.ram u :=
      needed (frame.mono fun _ hp => inodeInput (area hp)) (liveNeeded live)
    have must : ∀ z, Released (view b) i ad ret z → Needed z.ram u := by
      intro z hz
      rw [hz.releasedRam,← hy.releasedRam]
      exact final
    have hit := (ticks t lower upper).1
    rintro p (slot | pool)
    · exact hit.control.1.1.1.2.2 p (.inr ⟨u,must,slot⟩)
    · exact cleanupPool sel.ready.world (.trap (project hit).avoid.1.1.1) p pool
  · intro v used
    rw [← hy.releasedRam]
    exact SlotModel.FsRecovery.Close.NoAllocationOn.ofFrame (U := fun _ => True)
      (frame.mono fun _ hp => SlotModel.FsRecovery.Close.UsedBytes.input hp) v trivial used

end Kernel.Proofs.Direct.ProcessFilePool
