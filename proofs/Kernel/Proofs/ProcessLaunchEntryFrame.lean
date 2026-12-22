import Kernel.Proofs.ProcessLaunchFrames
import Kernel.Proofs.RegistryPCFirstLaunch
import Kernel.Proofs.ScheduleRunIretReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open RoleLoader Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model x y z : PlatformState} {i j : Nat} {up : Bool} {s : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem programStable (hw : valid w) (p : Addr) (hp : ProgramKeep s p) :
    Resume.StableByte w p :=
  hp.elim (fun table => Inputs.stable hw (Inputs.tables (UserState.pages_area s p table)))
    (ProgramData.stable hw p)

omit [Kernel.Proofs.NetworkConfig] in
private theorem outsideWorkspace (p : Addr) (hp : ProgramData s p) :
    ¬ SlotModel.Workspace p := by
  intro inKernel
  have bounds := inKernel.bounds
  have low : 47*2^30 ≤ (c6iMetalLayout.slotBase s).toNat := (c6iMetalLayout_slotBounds s).1
  unfold ProgramData Window at hp
  omega

theorem outsideLaunch {o : StepObs} (h : LaunchStep w e sig i x y o) :
    Frame (ProgramData s) x.cpu.external y.cpu.external := by
  rcases h with (pause | ⟨op,ret⟩) | control
  · apply pause.stable.mono
    cases pause with
    | enter p => exact ProgramData.stable p.before.world
    | leave p => exact ProgramData.stable p.ready.world
  · obtain ⟨t,issue,svc⟩ := ret.bus
    have cpu := issue.frame
    rw [(raised_fields (sig i) x).2.2.2.2.1] at cpu
    exact (cpu.mono (outsideWorkspace (s := s))).trans
      (svc.frame.mono fun p hp => (ProgramData.stable ret.before.world p hp).2)
  · exact control.frame.mono fun p hp => (ProgramData.stable control.ready.world p hp).2

theorem launchFrame (h : Span e sig (LaunchStep w e sig) i x j y) :
    Frame (ProgramData s) x.cpu.external y.cpu.external :=
  h.fold (fun _ t => Frame (ProgramData s) x.cpu.external t.cpu.external) (.refl _)
    fun _ _ _ _ old _ step => old.trans (outsideLaunch step)

theorem firstFrame (hw : valid w)
    (keep : Frame (Registry.consoleKeep w) x.cpu.external y.cpu.external)
    (ret : Registry.FirstLaunch w e sig model up i y j z) :
    Frame (ProgramKeep s) x.cpu.external z.cpu.external := by
  obtain ⟨_,_,_,_,path,_,start,entry⟩ := ret.via
  refine Frame.trans (keep.mono ?_) (program_frame ?_ ?_)
  · intro p hp
    have high := programHigh hp
    refine ⟨programStable hw p hp,?_,?_,?_⟩
    · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
      rcases hp with table | data
      · have := (UserState.pages_area s p table).2
        omega
      · have range : ∀ u : Fin 16, (c6iMetalLayout.slotBase u).toNat = 0xbc0000000 ∨
            0xbc4000000 ≤ (c6iMetalLayout.slotBase u).toNat := by decide
        have := range s
        unfold ProgramData Window at data
        omega
    all_goals unfold Window; omega
  · refine (start.frame.mono ?_).trans (entry.frame.mono ?_)
    · intro p hp
      have area := UserState.pages_area s p hp
      have := area.1
      refine ⟨Inputs.tables area,?_,?_,?_⟩
      · unfold SlotModel.Schedule.offStack Window; omega
      all_goals unfold Window; omega
    · intro p hp
      have area := UserState.pages_area s p hp
      have := area.1
      refine ⟨Inputs.tables area,?_⟩
      change (¬ Window 0x123ff50 176 p) ∧ ¬ Window 0x20d4dc 4 p
      unfold Window
      omega
  · exact (launchFrame (path.map fun _ _ _ _ _ tick => tick.1.1.launch)).trans
      (launchFrame (entry.path.map fun _ _ _ _ _ tick => tick.1))

end Kernel.Proofs.Direct.ProcessLaunch
