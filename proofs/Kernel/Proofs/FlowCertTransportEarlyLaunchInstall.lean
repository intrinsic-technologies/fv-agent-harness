import Kernel.Proofs.FlowCertTransportEarlyLaunchSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Launch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry Kernel.Spec.Elf
open Kernel.Proofs.Direct.RunGuardCold
open DenialVisit (PassiveBytes)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {b a c : PlatformState} {k i j n : Nat} {o : StepObs} {ip sp : Addr}

open SlotModel.Schedule (StartupBytes InstallBytes)
open SlotModel (Ready KernelState kernelHandler)
open Schedule (StartDetail)
open ProcessRun (fieldAddr)

variable {pid : BitVec 32}

theorem installService (env : EnvValid c6iMetalLayout e) (ready : Ready w e b) (s : KernelState b)
    (pc : b.cpu.RIP = 0x20815d) (rsp : b.cpu.GPR[4] = 0x123ffd0)
    (counters : RoleLoader.Counters b.cpu.external pid)
    (run : memLoad b.cpu.external (fieldAddr 0 688) 32 = 1)
    (ctx : RoleLoader.Context b.cpu.external 0 ip sp)
    (branch : Schedule.Installed b.cpu.external (some 0)) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 86 k b
      (fun _ c => SlotModel.Schedule.Startup w e ip sp b c ∧ FxState.ValidMXCSR c.cpu.MXCSR) := by
  have cert := ScanLog.Checked.SlotModel.Schedule.boot_to_restore
    (x := view b) pc rsp counters run
  have pickPlan := ParkInstallTick.followScan (i := k) (sig := sig) (kernelHandler env)
    ready s cert (.refl _)
  refine (ParkInstallTick.start pickPlan).bind (m := 27) ?_
  rintro j a ⟨ha,sa,keep,data,y,pick,mt⟩
  have target := pick.target mt counters ctx (branch.kept keep)
  apply (ParkSteps.SlotModel.Schedule.install_slot_logged (sig := sig) (k := j) env ha sa
    (pick.site mt) target).weaken
  rintro _ c ⟨loaded,mx⟩
  refine ⟨?_,mx⟩
  have frame : Frame StartupBytes b.cpu.external c.cpu.external :=
    (pick.frame.mono fun _ hp => hp.2.1).trans ((mt.mem.mono fun _ hp => hp.1).trans
      (loaded.frame.mono fun _ hp => hp.install))
  have stack := InstallBytes.outer.mono fun _ hp => hp.input
  have word := (mt.mem.load (n := 64) stack).trans pick.outer
  exact ⟨loaded.ready,loaded.kernel,loaded.atRestore,loaded.root,
    (loaded.frame.load (n := 64) InstallBytes.outer).trans word,
    ctx.frame (frame.mono fun _ hp => StartupBytes.context hp),
    fun sys => loaded.system (sys.transfer keep.regs),loaded.debugctl.trans data.debugctl,
    frame,loaded.ordinary,loaded.fs,loaded.gs⟩

end Kernel.Proofs.Direct.NetRun.Early.Launch
