import Kernel.Proofs.RegistryPCWipeTick
import Kernel.Proofs.RegistryPCStartUser
import Kernel.Proofs.DmaRunBootDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Direct Direct.KeyHandoff
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model a b c : PlatformState} {i j k : Nat} {o : StepObs}

namespace Wipe

theorem preserve (h : WipeCheck w e sig i a c o) :
    RunService.CpuDma e sig i a ∧ EgressRun.RegisterStep e sig i a c o := by
  refine ⟨?_,h.register⟩
  rcases casesOf h with ⟨_,s⟩ | q
  · obtain ⟨_,iss,_⟩ := s.actual
    have fr := iss.frame
    rw [(raised_fields (sig i) a).2.2.2.2.1] at fr
    exact ⟨_,iss.uniform.1.ram,fr.mono fun _ hp irq =>
      InterruptFrame.off_nic s.before.cpu.world irq (.inl hp)⟩
  · exact DmaRun.quiet_dma q

theorem device (hb : Booted pin w e model) (dev : DmaRun.BootDevice e sig model up i a)
    (out : WipeReturned w e sig i a j c) : DmaRun.BootDevice e sig model up j c :=
  dev.through hb out.protectedSteps (fun h => ⟨h.1.tracked.quiet.2.2,(preserve h.1).1⟩)
    (fun h => (preserve h.1).2) (out.frame.mono fun _ hp =>
      Inputs.stable hb.1 (RunService.counter_input hp))

theorem afterReturn (hb : Booted pin w e model) (h : WipeCaller w e sig model up i a)
    (tables : UserRun.TableFrame model a) (sys : UserState.System a.cpu)
    (dbg : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig model up i a) (done : WipeReturned w e sig i a j b) :
    Scheduled w e sig model up j b ∧ DmaRun.BootDevice e sig model up j b ∧
    Resume.PlanCost e sig (FirstStep w e sig) 243 j b
      (BootPair.FirstVisit (FirstLaunch w e sig model up j b)) := by
  obtain ⟨sched,init,before,_,cpu⟩ := h.advance done.protectedSteps
    (fun chk => ⟨chk.cpu.1,chk.cpu.2,chk.tracked.quiet.2.2,chk.register,.wipeStep chk⟩) done.ready done.frame
  have io := device hb dev done
  have ctl : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [cpu.debugctl,dbg]
  exact ⟨sched,io,sched.startUserLogged hb before (tables.trans (.stable hb.1 done.frame))
    done.pc done.sp init (cpu.system sys) ctl (by cases io <;> assumption)⟩

theorem launch (hb : Booted pin w e model) (h : WipeCaller w e sig model up i a)
    (pc : a.cpu.RIP = 0x208c49) (tables : UserRun.TableFrame model a)
    (sys : UserState.System a.cpu) (dbg : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig model up i a) :
    Resume.PlanCost e sig (Assembly.Tick w e sig model) 249 i a
      (BootPair.FirstVisit (fun k c => ∃ j b, WipeReturned w e sig i a j b ∧
        DmaRun.BootDevice e sig model up j b ∧ Scheduled w e sig model up j b ∧
        Span e sig (FirstStep w e sig) j b k c ∧ FirstLaunch w e sig model up j b k c)) := by
  have first := wipePlan (sig := sig) (i := i) hb.2.1 h.ready pc h.sp h.ret
  refine (first.map (Q := Assembly.Tick w e sig model) (fun _ _ _ _ _ s => tick s)).bind
    (m := 243) ?_
  intro j b done
  obtain ⟨sched,io,next⟩ := afterReturn hb h tables sys dbg dev done
  apply (next.history.map (Q := Assembly.Tick w e sig model) (fun _ _ _ _ _ s => s.tick)).weaken
  rintro k c ⟨log,_,slot,out⟩
  exact ⟨slot,j,b,done,io,sched,log,out⟩

end Wipe

end Kernel.Proofs.Registry
