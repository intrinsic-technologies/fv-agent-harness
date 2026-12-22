import Kernel.Proofs.ScheduleRunLogInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {i : Fin 16} {v ip sp pc : Addr} {x y : View} {gs : Bool} {pid : BitVec 32}

theorem startup_logged (env : EnvValid c6iMetalLayout e) (ready : Ready w e b) (s : KernelState b)
    (pc : b.cpu.RIP = 0x20815d) (rsp : b.cpu.GPR[4] = 0x123ffd0)
    (counters : RoleLoader.Counters b.cpu.external pid)
    (run : memLoad b.cpu.external (fieldAddr 0 688) 32 = 1)
    (ctx : RoleLoader.Context b.cpu.external 0 ip sp)
    (branch : Installed b.cpu.external (some 0)) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 86 k b
      (fun _ c => Startup w e ip sp b c ∧ FxState.ValidMXCSR c.cpu.MXCSR) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.boot_to_restore
    (x := view b) pc rsp counters run
  refine (start_block_logged (Logged.follow (i := k) (kernelHandler env) ready s cert (.refl _))).bind
    (m := 27) ?_
  rintro j a ⟨ha,sa,keep,data,y,pick,mt⟩
  have target := pick.target mt counters ctx (branch.kept keep)
  apply (install_slot_logged (sig := sig) (k := j) env ha sa (pick.site mt) target).weaken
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

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {b a : PlatformState} {i : Nat} {ip sp : Addr} {pid : BitVec 32}

theorem Scheduled.startupLogged (h : Scheduled w e sig b online i a) (env : EnvValid c6iMetalLayout e)
    (pc : a.cpu.RIP = 0x20815d) (rsp : a.cpu.GPR[4] = 0x123ffd0)
    (counters : RoleLoader.Counters a.cpu.external pid)
    (run : memLoad a.cpu.external (ProcessRun.fieldAddr 0 688) 32 = 1)
    (ctx : RoleLoader.Context a.cpu.external 0 ip sp) :
    Resume.PlanCost e sig (Logged e sig (StartDetail w e sig)) 86 i a (fun k t =>
      Scheduled w e sig b online k t ∧ SlotModel.Schedule.Startup w e ip sp a t ∧ FxState.ValidMXCSR t.cpu.MXCSR) := by
  have branch : Installed a.cpu.external (some 0) := (h.service.memory.image.slots 0).supervisor
  apply (SlotModel.Schedule.startup_logged (sig := sig) (k := i) env h.ready h.kernel pc rsp
    counters run ctx branch).history.weaken
  rintro j c ⟨path,_,out,mx⟩
  exact ⟨h.started (path.map fun _ _ _ _ _ step => ⟨step.1.1.toStartCheck,step.2⟩) out,out,mx⟩

end Kernel.Proofs.Registry
