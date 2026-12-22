import Kernel.Proofs.ScheduleRunStartupFrameBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {ip sp : Addr} {pid : BitVec 32} {x y z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem BootFx.site (h : BootFx x y) (mt : Matches y (view a)) : LoadSite 0 a := by
  have r : a.cpu.GPR = y.regs := mt.regs
  have rd : Inside Inputs 0x123ff18 8 := by direct_bounds
  exact ⟨mt.pc.trans h.pc,by rw [r,h.sp],by rw [r,h.src],r.symm ▸ h.saved,
    (mt.mem.load (n := 64) rd).trans h.word⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BootFx.target (h : BootFx x y) (mt : Matches y z)
    (counters : RoleLoader.Counters x.ram pid) (ctx : RoleLoader.Context x.ram 0 ip sp)
    (branch : Installed z.ram (some 0)) : LoadTarget 0 0 z.ram := by
  have post : RoleLoader.Context z.ram 0 ip sp :=
    (h.context ctx).frame (mt.mem.mono fun _ hp => (StartupBytes.context hp).1)
  have rd : Inside Inputs 0x20d1f0 4 := currentSlot.mono fun _ hp => hp.input
  have cur : current z.ram = 0xffffffff :=
    (mt.mem.load (n := 32) rd).trans (boot_controls h.frame counters).current
  exact ⟨FxState.valid_loaded (i := 0) post.fx,branch,by rw [cur]; decide,
    post.root,post.fs,by decide⟩

structure Startup (w : InitialWorld) (e : PlatformEnv) (ip sp : Addr)
    (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  atRestore : AtRestore 0 c.cpu.external (view c)
  root : c.cpu.CR3 = c6iMetalLayout.slotPml4 0
  outer : memLoad c.cpu.external 0x123ff48 64 = 0x2071e4
  context : RoleLoader.Context c.cpu.external 0 ip sp
  system : UserState.System b.cpu → UserState.System c.cpu
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL
  frame : Frame StartupBytes b.cpu.external c.cpu.external
  ordinary : UserAccess.OrdinaryData c.cpu
  fs : Get_Segment_Base c.cpu.FS = .ok 0
  gs : Get_Segment_Base c.cpu.GS = .ok 0

theorem startup (env : EnvValid c6iMetalLayout e) (ready : Ready w e b) (s : KernelState b)
    (pc : b.cpu.RIP = 0x20815d) (rsp : b.cpu.GPR[4] = 0x123ffd0)
    (counters : RoleLoader.Counters b.cpu.external pid)
    (run : memLoad b.cpu.external (fieldAddr 0 688) 32 = 1)
    (ctx : RoleLoader.Context b.cpu.external 0 ip sp)
    (branch : Installed b.cpu.external (some 0)) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 86 k b
      (fun _ c => Startup w e ip sp b c) := by
  refine (detailed_block (boot_to_restore_plan (x := view b) (k := k) env ready s pc rsp
    counters run (.refl _))).bind (m := 27) ?_
  rintro j a ⟨ha,sa,keep,data,y,pick,mt⟩
  have target := pick.target mt counters ctx (branch.kept keep)
  apply (install_slot (sig := sig) (k := j) env ha sa (pick.site mt) target).weaken
  intro _ c loaded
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
