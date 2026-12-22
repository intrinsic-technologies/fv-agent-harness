import Kernel.Proofs.ProcessOutExecTrace
import Kernel.Proofs.ProcessOutExecAlong
import Kernel.Proofs.ProcessOutExecFiles
import Kernel.Proofs.ProcessOutReleaseLiveCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open ProcessView.Files (Inode generation size)
open NetRun.DenialVisit (Widen)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open SlotModel.ProcessRun (releasedRam AtCleanup Released)
open RunGuardCold.ScanLog (TrapTick)
open ProcessFiles (inodeInput generation_read size_read)
open Release.Live (Needed area needed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {P : Addr → Prop} {Q : View → Prop} {k : Nat} {a b : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem liveNeeded {m : Ram} {u : Inode}
    (live : u = 0 ∨ generation m u ≠ 0 ∨ 0 < size m u) : Needed m u := by
  rw [generation_read,size_read] at live
  rcases live with root | gen | len
  · exact .inl root
  · exact .inr (.inl gen)
  exact .inr (.inr (fun zero => by rw [zero] at len; exact (by decide : ¬ 0 < (0#64).toNat) len))

private theorem project (tick : TrapTick (Release.Live.Kept P Q) w e sig k a b o) :
    TrapTick P w e sig k a b o := by
  obtain ⟨⟨⟨⟨⟨step,safe,fr⟩,ctrl⟩,mx⟩,skip⟩,rx,stores⟩ := tick
  exact ⟨⟨⟨⟨⟨step,safe,fr.mono fun _ hp => .inl hp⟩,ctrl⟩,mx⟩,skip⟩,rx,
    stores.imp_right fun h => h.mono fun _ hp => .inl hp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem liveInput (inp : ∀ p, P p → Inputs p) (p : Addr) (hp : Release.Live.Kept P Q p) :
    Inputs p := by
  rcases hp with hp | ⟨_,_,hp⟩
  · exact inp _ hp
  · exact inodeInput (area hp)

theorem releaseAlong (release : Release.Live.ExitRelease) (put : Release.Live.Put) :
    ReleaseAlong := by
  intro w e sig k b s i ad ret he sel pc sp arg ha fetch r cur
  let U := UsedAt (releasedRam (view b) i ad)
  let q : Sample := ⟨b.cpu.oracle,0⟩
  have cert := release (x := view b) (U := U) pc sp arg ha fetch r (fun _ h => h) put q
  have rows := SlotModel.ProcessRun.Reap.Live.exitReleaseAvoid (x := view b)
    (U := U) pc sp arg ha fetch r (fun _ h => h)
  have plan := selectedPair (k := k) (sig := sig)
    (liveInput (P := Widen (ReleaseP U)) (Q := Released (view b) i ad ret)
      (Widen.input fun _ h => ReleaseP.input h))
    (Widen.input fun _ h => ReleaseP.input h) sel he cert rows (.refl _) fun _ done => done.tables ha
  apply (plan.history.map (Q := TrapTick (Widen (ReleaseP U)) w e sig)
    (fun _ _ _ _ _ step => project step.toTrapTick)).weaken
  rintro j c ⟨path,lo,sc,keep,data,cache,_,y,hy,mt⟩
  have history := path.map (Q := TrapTick (Widen (ReleaseP U)) w e sig)
    fun _ _ _ _ _ hit => project hit.toTrapTick
  have out := AtCleanup.of_match sc keep data cache ha r.paging hy mt
  have frame : Frame Inputs y.ram c.cpu.external := mt.mem
  refine ⟨⟨history.map (fun _ _ _ _ _ hit => .trap hit.avoid.1.1.1),lo,out,out.current cur⟩,?_,
    (hy.retains ha).trans (Retains.ofFiles
      (frame.mono fun _ hp => Journal.kept_input (.inr hp))),
    history.map (fun _ _ _ _ _ hit => hit.avoid),?_⟩
  · intro start state covered u live t lower upper
    obtain ⟨_,actual,ticks⟩ := path.traced state covered
    rw [actual] at live
    have final : Needed y.ram u :=
      needed (frame.mono fun _ hp => inodeInput (area hp)) (liveNeeded live)
    have must : ∀ z, Released (view b) i ad ret z → Needed z.ram u := by
      intro z hz
      rw [hz.releasedRam,← hy.releasedRam]
      exact final
    have hit := ticks t lower upper
    rintro p (slot | pool)
    · exact hit.control.1.1.1.2.2 p (.inr ⟨u,must,slot⟩)
    · exact cleanupPool sel.ready.world (.trap (project hit.toTrapTick).avoid.1.1.1) p pool
  · intro v used
    rw [← hy.releasedRam]
    exact SlotModel.FsRecovery.Close.NoAllocationOn.ofFrame (U := fun _ => True)
      (frame.mono fun _ hp => SlotModel.FsRecovery.Close.UsedBytes.input hp) v trivial used

end Kernel.Proofs.Direct.ProcessOutside.Exec
