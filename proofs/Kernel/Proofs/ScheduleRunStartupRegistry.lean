import Kernel.Proofs.ScheduleRunStartupFirst
import Kernel.Proofs.ScheduleRunStartRegister

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Direct Direct.Schedule Direct.SlotModel.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {b a c : PlatformState} {i j : Nat} {ip sp p : Addr} {m n : Ram} {pid : BitVec 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem switch_boot_bytes (hw : valid w) (tables : Frame BootPT.area m n)
    (outside : Frame (SlotModel.NanoTime.outside w) m n) : Frame bootBytes m n := by
  rintro q (((pt | desc) | ⟨u,slot⟩) | ist)
  · exact tables _ pt
  · exact outside _ ⟨(Gdt.fixed hw desc).1,SlotModel.Workspace.descriptors desc⟩
  · exact outside _ (SlotModel.NanoTime.slot_outside hw u q slot)
  · refine outside _ ⟨(exception_fixed hw (.inr ist)).1,fun hit => ?_⟩
    have := hit.bounds
    unfold Window at ist
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem startup_cells (hp : roleBytes p ∨ fileBytes p) : StartupBytes p := by
  have bound : 0x20d210 ≤ p.toNat ∧ p.toNat < 0x222ae0 := by
    rcases hp with ⟨u,h⟩ | h
    · unfold Window at h
      omega
    · exact file_bounds h
  refine ⟨scheduler_inputs (.inr (.inl hp)),?_,?_,?_⟩
  all_goals simp only [offStack,Window]; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem startup_flag (hp : Window 0x62a9d8 4 p) : StartupBytes p := by
  have input := scheduler_inputs (q := p) (.inr (.inr (.inl hp)))
  unfold Window at hp
  refine ⟨input,?_,?_,?_⟩
  all_goals simp only [offStack,Window]; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem startup_service (hw : valid w) (f : Frame StartupBytes m n)
    (outside : Frame (SlotModel.NanoTime.outside w) m n) : Frame serviceBytes m n := by
  have tables : Frame BootPT.area m n :=
    f.mono fun _ hp => StartupBytes.held (i := 0) (.inl hp)
  have mem := switch_boot_bytes hw tables outside
  rintro q (h | h)
  · exact mem q h
  · exact f q (startup_cells h)

theorem Scheduled.started (h : Scheduled w e sig b online i a)
    (path : Span e sig (PC.protect (StartCheck w e sig)) i a j c)
    (out : SlotModel.Schedule.Startup w e ip sp a c) : Scheduled w e sig b online j c := by
  have keep : Frame (SlotModel.NanoTime.outside w) a.cpu.external c.cpu.external :=
    path.fold (fun _ t => Frame (SlotModel.NanoTime.outside w) a.cpu.external t.cpu.external)
      (.refl _) fun _ _ _ _ prev _ step => prev.trans step.1.outside
  obtain ⟨_,next,atK⟩ := path.traced h.state h.covered
  refine ⟨out.ready,out.kernel,next,h.prior.through ?_,
    h.service.frame (startup_service h.ready.world out.frame keep),
    h.pages.frame (scheduler_key h.ready.world keep),
    online_through h.status h.state h.covered h.ready.dma path
      (fun _ _ _ _ check => ⟨check.1.launch.live.quiet.2.2,check.1.register⟩)
      (.frame (out.frame.mono fun _ hp => startup_flag hp))⟩
  intro k lo hi
  rw [(atK k lo hi).1.priv.1]
  decide

theorem Scheduled.startupPlan (h : Scheduled w e sig b online i a) (env : EnvValid c6iMetalLayout e)
    (pc : a.cpu.RIP = 0x20815d) (rsp : a.cpu.GPR[4] = 0x123ffd0)
    (counters : RoleLoader.Counters a.cpu.external pid)
    (run : memLoad a.cpu.external (ProcessRun.fieldAddr 0 688) 32 = 1)
    (ctx : RoleLoader.Context a.cpu.external 0 ip sp) :
    Resume.PlanCost e sig (PC.protect (StartDetail w e sig)) 86 i a (fun k t =>
      Scheduled w e sig b online k t ∧ SlotModel.Schedule.Startup w e ip sp a t) := by
  have branch : Installed a.cpu.external (some 0) := (h.service.memory.image.slots 0).supervisor
  apply (SlotModel.Schedule.startup (sig := sig) (k := i) env h.ready h.kernel pc rsp
    counters run ctx branch).history.weaken
  rintro j c ⟨path,_,out⟩
  exact ⟨h.started (path.map fun _ _ _ _ _ step => ⟨step.1.toStartCheck,step.2⟩) out,out⟩

end Kernel.Proofs.Registry
