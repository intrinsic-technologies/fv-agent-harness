import Kernel.Proofs.ProcessRingsReleaseReplay
import Kernel.Proofs.ProcessRingsReleaseTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr lm)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b c : PlatformState} {s i : Fin 16} {ad ret : Addr}
  {P : Addr → Prop} {o : StepObs} {x : View} {Q : View → Prop}

namespace RunGuardCold.ScanLog

omit [Kernel.Proofs.NetworkConfig] in
theorem otherSites (h : Registry.PC.Avoid.OtherCert P n x Q) : AvoidCert P Mark n x Q := by
  induction h with
  | done ok => exact .done ok
  | issue site pc guard safe _ ih => exact .issue ⟨site.1,site.2⟩ pc guard safe ih

theorem TrapTick.avoid (t : TrapTick (Widen P) w e sig k b c o) :
    SlotModel.FaultDispatch.AvoidTrap.Step P w e sig k b c o := by
  obtain ⟨⟨step,safe,fr⟩,ctrl⟩ := t.control.1.1
  exact ⟨⟨⟨step,ctrl⟩,fr.mono (fun _ hp => .inl hp),safe⟩,t.control.2⟩

theorem selectedTrace (inp : ∀ p, P p → Inputs p) (h : SlotModel.Trap.Selected w e s b)
    (he : EnvValid c6iMetalLayout e)
    (proof : ProcessRings.Release.OtherCode P n x Q) (mt : Direct.Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (LiveTrapTick P w e sig) n k b
      (fun _ c => SlotModel.Trap.Selected w e s c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  apply (followRelease (k := k) (sig := sig) (SlotModel.Trap.handler he) h.ready h.memory.trap h.seg
    (fun p hp => Inputs.stable h.ready.world (inp p hp)) proof mt).history.weaken
  rintro j c ⟨path,_,hc,back,sc,keep,data,cache,mx,y,q,mc⟩
  have pt := mt.mem.mono (Q := BootPT.area) fun _ hp => Direct.Inputs.tables hp
  have frames : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    exact (mc.mem p (Direct.Inputs.tables hp)).trans ((tables y q p hp).trans (pt p hp).symm)
  have steps := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit =>
    hit.control.1.1.1.1
  exact ⟨⟨hc,sc,h.system.transfer keep.regs,hc.image h.image frames,keep.root.trans h.root,
    SlotModel.Trap.Checked.memory steps h.ready hc keep h.memory back,
    by rw [data.debugctl]; exact h.off⟩,keep,data,cache,mx,y,q,mc⟩

end RunGuardCold.ScanLog

namespace SlotModel
open FsRecovery.Close (ReleaseP UsedAt Retains)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (releaseCost releasedRam AtCleanup)

omit [Kernel.Proofs.NetworkConfig] in
theorem ProcessRun.positiveRelease (x : View) (i : Fin 16) (ad : Addr) :
    0 < releaseCost x i ad := by
  unfold releaseCost
  omega

theorem ProcessRun.releaseTrace (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200f70) (sp : b.cpu.GPR[4] = ad+40#64)
    (arg : b.cpu.GPR[7] = entryAddr i) (ha : ExitStack ad)
    (fetch : memLoad b.cpu.external (ad+40) 64 = ret) (r : Resources i b.cpu.external)
    (cur : ramReadU32 b.cpu.external lm.currentSlotAddr = s.val.toUInt32) :
    Resume.PlanCost e sig (RunGuardCold.ScanLog.LiveTrapTick
      (Widen (ReleaseP (UsedAt (releasedRam (view b) i ad)))) w e sig)
      (releaseCost (view b) i ad) k b
      (fun j c => ReleaseVisit w e sig s i ad ret k b j c ∧
        Retains b.cpu.external c.cpu.external ∧
        Span e sig (FaultDispatch.AvoidTrap.Step
          (ReleaseP (UsedAt (releasedRam (view b) i ad))) w e sig) k b j c ∧
        ∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view b) i ad) q) := by
  have cert := ProcessRun.Reap.Live.exitReleaseAvoid (x := view b)
    (U := UsedAt (releasedRam (view b) i ad)) pc sp arg ha fetch r (fun _ h => h)
  have plan := RunGuardCold.ScanLog.selectedTrace (k := k) (sig := sig)
    (Widen.input fun _ hp => FsRecovery.Close.ReleaseP.input hp)
    sel he cert (.refl _) fun _ done => done.tables ha
  apply plan.history.weaken
  rintro _ c ⟨history,lo,sc,keep,data,cache,_,y,hy,mt⟩
  have out := AtCleanup.of_match sc keep data cache ha r.paging hy mt
  have frame : Frame Inputs y.ram c.cpu.external := mt.mem
  refine ⟨⟨history.map (fun _ _ _ _ _ hit => .trap hit.toTrapTick.avoid.1.1.1),lo,out,out.current cur⟩,
    (hy.retains ha).trans (Retains.ofFiles
      (frame.mono fun _ hp => Registry.PC.Journal.kept_input (.inr hp))),
    history.map (fun _ _ _ _ _ hit => hit.toTrapTick.avoid),?_⟩
  intro q used
  rw [← hy.releasedRam]
  exact FsRecovery.Close.NoAllocationOn.ofFrame (U := fun _ => True)
    (frame.mono fun _ hp => FsRecovery.Close.UsedBytes.input hp) q trivial used

end SlotModel
end Kernel.Proofs.Direct
