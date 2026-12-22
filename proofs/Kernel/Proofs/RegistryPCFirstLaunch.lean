import Kernel.Proofs.ScheduleRunStartupRegistry
import Kernel.Proofs.ScheduleRunStartupFrame
import Kernel.Proofs.ScheduleRunRecorded
import Kernel.Proofs.RoleLoaderInitial
import Kernel.Proofs.RegistryPCAssembly
import Kernel.Proofs.RunServiceRegistration
import Kernel.Proofs.ScheduleRunNext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Elf
open Kernel.Spec.Guarantees.Definitions Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model a b c : PlatformState} {i k j : Nat} {o : StepObs}

def FirstStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => PC.protect (Schedule.StartLog w e sig) k b c o ∨
    PC.Journal.Controlled w e sig k b c o

theorem FirstStep.tick (h : FirstStep w e sig k b c o) :
    Assembly.Tick w e sig model k b c o := by
  rcases h with ⟨⟨s,reg⟩,_⟩ | ret
  · exact ⟨s.priv.1,reg.control,s.toStartCheck.run,s.launch.modelReplay,.inl s.launch.live.uart⟩
  · exact ret.tick

structure FirstLaunch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (up : Bool) (i : Nat) (a : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  via : ∃ k b, i + 86 ≤ k ∧ k + 157 ≤ j ∧
    Span e sig (PC.protect (Schedule.StartLog w e sig)) i a k b ∧
    Scheduled w e sig model up k b ∧
    SlotModel.Schedule.Startup w e (bump (elfEntry w.elfService)) 0x103feffc0 a b ∧
    FirstTrace w e sig model up k b (bump (elfEntry w.elfService)) 0x103feffc0 j c
  user : Assembly.User w e sig model j c 0
  tools : RoleLoader.Context c.cpu.external 1 (bump (elfEntry w.elfTools)) 0x103feffc0
  device : if up then RunService.Managed e sig model 0 j c else RunService.Unused e sig model j c
  debt : EgressRun.UserDebt w (traceWith e sig model) (obsWith e sig model) j c

theorem FirstLaunch.initial (h : FirstLaunch w e sig model up i a j c) :
    FirstState (traceWith e sig model) j := by
  obtain ⟨_,_,_,_,_,_,_,entry⟩ := h.via
  exact entry.initial

theorem FirstLaunch.owner (h : FirstLaunch w e sig model up i a j c) :
    SlotModel.Schedule.owner c.cpu.external = 0 := by
  obtain ⟨_,_,_,_,_,_,start,entry⟩ := h.via
  exact entry.owner start.atRestore.owned

theorem FirstLaunch.mode (h : FirstLaunch w e sig model up i a j c) :
    memLoad c.cpu.external (SlotModel.Schedule.modeAddr 0) 32 = 0 := by
  obtain ⟨_,_,_,_,_,_,_,entry⟩ := h.via
  exact entry.mode

theorem Startup.device (hb : Booted pin w e model)
    (path : Span e sig (PC.protect (Schedule.StartCheck w e sig)) i a k b)
    (fr : Frame SlotModel.Schedule.StartupBytes a.cpu.external b.cpu.external)
    (dev : if up then DmaRun.ReadyBoot e sig model i a else RunService.Unused e sig model i a) :
    if up then DmaRun.ReadyBoot e sig model k b else RunService.Unused e sig model k b := by
  cases up with
  | true =>
    exact Startup.online hb path dev (fr.mono fun _ hp => SlotModel.Schedule.StartupBytes.driver (.inl hp))
  | false => exact Startup.offline hb path dev

theorem Scheduled.startRecorded (h : Scheduled w e sig model up i a)
    (hb : Booted pin w e model)
    (before : PC.Before (traceWith e sig model) i) (tables : UserRun.TableFrame model a)
    (init : RoleLoader.Initial w a.cpu.external)
    (sys : UserState.System a.cpu) (dbg : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : if up then DmaRun.ReadyBoot e sig model i a else RunService.Unused e sig model i a)
    (plan : Resume.PlanCost e sig (PC.protect (Schedule.StartLog w e sig)) 86 i a
      (fun k b => Scheduled w e sig model up k b ∧
        SlotModel.Schedule.Startup w e (bump (elfEntry w.elfService)) 0x103feffc0 a b ∧
        FxState.ValidMXCSR b.cpu.MXCSR)) :
    Resume.PlanCost e sig (FirstStep w e sig) 243 i a
      (BootPair.FirstVisit (FirstLaunch w e sig model up i a)) := by
  refine (plan.history.map (Q := FirstStep w e sig) (fun _ _ _ _ _ hit => .inl hit)).bind
    (m := 157) ?_
  rintro k b ⟨log,lo,ready,start,mx⟩
  have path := log.map (Q := PC.protect (Schedule.StartCheck w e sig))
    (fun _ _ _ _ _ hit => ⟨hit.1.1.toStartCheck,hit.2⟩)
  have next := Startup.device (up := up) hb path start.frame dev
  have past := tables.trans (Startup.tables path)
  have off : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [start.debugctl,dbg]
  have r := start.atRestore
  have last := ready.firstChecked hb (before.through h.state h.covered log) past
    r.pc r.saved.off r.saved.tf r.sp start.outer start.context
    (RoleLoader.Role.entryLow .service hb.1) (by decide) start.root r.active
    (start.system sys) off start.ordinary
  apply (last.history.map (Q := FirstStep w e sig) (fun _ _ _ _ _ hit => .inr hit)).weaken
  rintro j c ⟨_,hi,slot,entry⟩
  have peer := (init.context .tools).frame
    (start.frame.mono fun _ hp => SlotModel.Schedule.StartupBytes.context hp)
  obtain ⟨post,debt⟩ := entry.device hb next
  exact ⟨slot,⟨k,b,lo,hi,log,ready,start,entry⟩,entry.assemble hb past mx next,
    entry.context peer (by decide),post,debt⟩

end Kernel.Proofs.Registry
