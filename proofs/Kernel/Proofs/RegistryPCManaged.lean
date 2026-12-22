import Kernel.Proofs.RegistryPCJournalLaunch
import Kernel.Proofs.BootContinuationLaunch
import Kernel.Proofs.DmaRunReadyBoot
import Kernel.Proofs.RunServiceManaged
import Kernel.Proofs.UserRunMarked
import Kernel.Proofs.UserRunBitmap
import Kernel.Proofs.ScheduleRunSelect
import Kernel.Proofs.BootContinuationProgress
import Kernel.Proofs.RegistryPCMxLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.Schedule.UserReturn Direct.RunService
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b a c : PlatformState} {i k j : Nat} {o : StepObs} {ip sp : Addr}
  {x y z : View} {up : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem restore_outside (restore : SlotModel.Schedule.Restored 0 0x2071e4 x y)
    (pop : SlotModel.Schedule.Popped (SlotModel.Schedule.flagsRam y.ram) z) :
    Frame (SlotModel.Schedule.OutsideRestore 0) x.ram z.ram := by
  rw [pop.ram]
  refine restore.frame.trans ?_
  unfold SlotModel.Schedule.flagsRam
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  apply hp.1
  change 0x123ffe8 ≤ p.toNat at lo
  change p.toNat < 0x123fff0 at hi
  change 0x123ff50 ≤ p.toNat ∧ p.toNat < 0x1240000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem restore_counters (restore : SlotModel.Schedule.Restored 0 0x2071e4 x y)
    (pop : SlotModel.Schedule.Popped (SlotModel.Schedule.flagsRam y.ram) z) :
    Frame CounterBytes x.ram z.ram :=
  (restore_outside restore pop).mono fun _ hp => DriverWord.outside (.inl hp) 0

def launchBytes (p : Addr) := Inputs p ∧ SlotModel.Schedule.OutsideRestore 0 p

omit [Kernel.Proofs.NetworkConfig] in
theorem launch_owner : Inside launchBytes 0x20d1f8 4 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  refine ⟨SlotModel.Workspace.input (SlotModel.fpuOwner.2.2 p lo hi),?_⟩
  change 0x20d1f8 ≤ p.toNat at lo
  change p.toNat < 0x20d1fc at hi
  change (¬ Window 0x123ff50 176 p) ∧ ¬ Window 0x20d4dc 4 p
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem launch_context {u : Fin 16} (other : u ≠ 0)
    {p : Addr} (hp : RoleLoader.ContextRegion u p) : launchBytes p := by
  have pos : 0 < u.val := Nat.pos_of_ne_zero (fun eq => other (Fin.ext eq))
  unfold RoleLoader.ContextRegion RoleLoader.SavedRegion Window at hp
  rw [RoleLoader.proc_nat] at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_⟩
  change (¬ Window 0x123ff50 176 p) ∧ ¬ Window 0x20d4dc 4 p
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem launch_frame (restore : SlotModel.Schedule.Restored 0 0x2071e4 (view b) y)
    (pop : SlotModel.Schedule.Popped (SlotModel.Schedule.flagsRam y.ram) z)
    (out : Entered 0 z ip sp c) : Frame launchBytes b.cpu.external c.cpu.external :=
  fun p hp => (out.frame p hp.1).trans (restore_outside restore pop p hp.2)

omit [Kernel.Proofs.NetworkConfig] in
theorem launch_reset {u : Fin 16} {ret : Addr}
    (restore : SlotModel.Schedule.Restored u ret x y)
    (pop : SlotModel.Schedule.Popped (SlotModel.Schedule.flagsRam y.ram) z)
    (out : Entered u z ip sp c) :
    memLoad c.cpu.external (SlotModel.Schedule.modeAddr u) 32 = 0 := by
  have inside := (SlotModel.Schedule.mode_inside u).mono (Q := Inputs)
    (fun _ hp => SlotModel.Workspace.input hp)
  rw [out.frame.load (n := 32) inside,pop.ram,SlotModel.Schedule.flagsRam]
  refine (read_past _ _ _ _ _ ?_).trans restore.reset
  unfold Separate
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  omega

theorem return_dma (check : CheckedReturn w e sig k a c o) :
    o.mmioWrites = [] ∧ CpuDma e sig k a := by
  rcases check with h | ⟨h,log,_⟩
  · exact ⟨h.live.quiet.2.2,.kernel h⟩
  · exact ⟨h.live.quiet.2.2,.noStores log h.stores⟩

theorem return_registers (check : CheckedReturn w e sig k a c o) :
    EgressRun.RegisterStep e sig k a c o := by
  rcases check with h | ⟨h,log,_⟩
  · exact .kernel h
  constructor
  · rw [h.live.quiet.2.2]
    intro _ mem
    contradiction
  · apply RunService.cpu_frame log
    rw [h.stores]
    intro _ _ mem
    contradiction

theorem return_state (hb : Booted pin w e model) (dev : DmaRun.ReadyBoot e sig model i b)
    (step : Span e sig (SlotModel.KernelChecked w e sig) i b k a)
    (restore : SlotModel.Schedule.Restored 0 0x2071e4 (view b) y)
    (pop : SlotModel.Schedule.Popped (SlotModel.Schedule.flagsRam y.ram) z)
    (mt : Matches z (view a)) (path : Span e sig (CheckedReturn w e sig) k a j c)
    (out : Entered 0 z ip sp c) : DmaRun.ReadyBoot e sig model j c := by
  have f : Frame CounterBytes z.ram a.cpu.external := mt.mem.mono fun _ => counter_input
  have next := dev.through hb step (fun h => ⟨h.live.quiet.2.2,.kernel h⟩)
    (fun h => .kernel h) ((restore_counters restore pop).trans f)
  exact next.through hb path (fun h => return_dma h) (fun h => return_registers h)
    fun p hp => (out.frame p (counter_input hp)).trans (f p hp).symm

structure FirstTrace (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (up : Bool) (i : Nat) (b : PlatformState)
    (ip sp : Addr) (j : Nat) (c : PlatformState) : Prop where
  first : BootPair.FirstEntry e sig model b ip sp j c
  result : Returned w e sig model up ip sp (SysTransition.sanitize 2) j c
  initial : FirstState (traceWith e sig model) j
  tables : UserRun.TableFrame model c
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  path : Span e sig (PC.protect (LaunchStep w e sig)) i b j c
  logged : Span e sig (PC.Journal.Exit w e sig) i b j c
  frame : Frame launchBytes b.cpu.external c.cpu.external
  mode : memLoad c.cpu.external (SlotModel.Schedule.modeAddr 0) 32 = 0
  receive : DmaRun.ReadyBoot e sig model i b → DmaRun.ReadyBoot e sig model j c
  regs : ∃ (x v u : View) (ret : Addr), RoleLoader.Context x.ram 0 ip sp ∧
    SlotModel.Schedule.Restored 0 ret x v ∧
    SlotModel.Schedule.Popped (SlotModel.Schedule.flagsRam v.ram) u ∧ Entered 0 u ip sp c

theorem Scheduled.firstChecked (h : Scheduled w e sig model up i b)
    (hb : Booted pin w e model)
    (before : PC.Before (traceWith e sig model) i) (tables : UserRun.TableFrame model b)
    (pc : b.cpu.RIP = 0x201fc1) (r12 : b.cpu.GPR[12] = SlotModel.Schedule.stride 0)
    (tf : b.cpu.GPR[3] = Schedule.stackTF) (rsp : b.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad b.cpu.external 0x123ff48 64 = 0x2071e4)
    (ctx : RoleLoader.Context b.cpu.external 0 ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (cur : memLoad b.cpu.external 0x20d1f0 32 = 0)
    (sys : UserState.System b.cpu) (dbg : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (ord : UserAccess.OrdinaryData b.cpu) :
    Resume.PlanCost e sig (PC.Journal.Controlled w e sig) 157 i b
      (BootPair.FirstVisit (FirstTrace w e sig model up i b ip sp)) := by
  have he := hb.2.1
  have guard := h.launch_plan he pc r12 tf rsp rd ctx ipLow spLow root cur
  have handler : SlotModel.KernelHandler w e sig := SlotModel.kernelHandler he
  have path := h.restoreLogged handler pc r12 tf rsp rd ctx ipLow spLow root cur
  refine (path.history.map (Q := PC.Journal.Controlled w e sig)
    (fun _ _ _ _ _ q => ⟨⟨.inl q.1.kernel,q.1.safe⟩,q.1.control⟩)).bind (m := 1) ?_
  rintro k a ⟨restoreLog,l₁,current,kept,data,mx,_,zero,selected,_,_,y,z,rest,pop,mt⟩
  have restorePath := restoreLog.map (Q := SlotModel.KernelChecked w e sig)
    (fun _ _ _ _ _ q => q.1.kernel)
  obtain ⟨ok,entry,userSp,fl⟩ := rest.initial ctx ipLow spLow
  have stack := rest.stack ok
  rw [entry,userSp,fl,← pop.ram] at stack
  have off : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [data.debugctl,dbg]
  have last := PC.Journal.iret (k := k) handler he current.ready current.kernel
    selected (sys.transfer kept.regs) current.service.memory off pop mt stack ipLow
  apply last.history.weaken
  rintro j c ⟨finalSteps,l₂,out,exit⟩
  have retLog := finalSteps.map (Q := PC.Journal.Exit w e sig) (fun _ _ _ _ _ q => q.1)
  have ret := retLog.map (Q := CheckedReturn w e sig) (fun _ _ _ _ _ q => q.1)
  obtain ⟨_,atJ,checks⟩ := ret.traced current.state current.covered
  have prior : Console.PreUser (traceWith e sig model) j := by
    apply current.prior.through
    intro l lo hi
    rw [(checks l lo hi).priv]
    decide
  have first : Kernel.Proofs.Checked.FirstUser (traceWith e sig model) j :=
    ⟨by rw [atJ]; exact out.source.slot.user.cpl,prior⟩
  have ax : z.regs[0] = 0 := by
    have eq : a.cpu.GPR = z.regs := mt.regs
    rw [← eq,zero]
  have user := out.ready exit current.kernel.data
    (ord.transfer data.ds data.es data.fs data.gs)
  have start : BootPair.FirstEntry e sig model b ip sp j c :=
    ⟨first,user,out.pc,out.rsp,out.rax.trans ax,
      (UserRun.TableFrame.block restorePath).trans exit.descriptors⟩
  obtain ⟨checked,result⟩ := start.registry h guard atJ (by omega)
  exact ⟨⟨out.source.slot.user.cpl,out.source.slot.active⟩,start,result,
    result.history (before.through h.state h.covered checked),tables.trans start.tables,
    exit.mxcsr.trans mx,checked,
    (restoreLog.map (Q := PC.Journal.Exit w e sig) (fun _ _ _ _ _ q =>
      ⟨.inl q.1.kernel,q.1.safe⟩)).trans retLog,
    launch_frame rest pop out,launch_reset rest pop out,
    fun dev => return_state hb dev restorePath rest pop mt ret out,
    ⟨view b,y,z,_,ctx,rest,pop,out⟩⟩

theorem FirstTrace.owner_eq (entry : FirstTrace w e sig model up i b ip sp j c) :
    SlotModel.Schedule.owner c.cpu.external = SlotModel.Schedule.owner b.cpu.external :=
  entry.frame.load (n := 32) launch_owner

theorem FirstTrace.owner (entry : FirstTrace w e sig model up i b ip sp j c)
    (start : SlotModel.Schedule.owner b.cpu.external = 0) :
    SlotModel.Schedule.owner c.cpu.external = 0 :=
  entry.owner_eq.trans start

theorem FirstTrace.context (entry : FirstTrace w e sig model up i b ip sp j c)
    {u : Fin 16} {pc rsp : Addr} (ctx : RoleLoader.Context b.cpu.external u pc rsp)
    (other : u ≠ 0) : RoleLoader.Context c.cpu.external u pc rsp :=
  ctx.frame (entry.frame.mono fun _ hp => launch_context other hp)

theorem FirstTrace.runnable (entry : FirstTrace w e sig model up i b ip sp j c)
    (u : Fin 16) (hu : u.val < 3) : ProcessRun.field c u ProcessRun.lm.procStateOff = 1 := by
  have field := entry.initial.topology.2.2.1 u
  rw [ite_eq_left hu,entry.result.state] at field
  exact field.2

theorem FirstTrace.current (entry : FirstTrace w e sig model up i b ip sp j c) :
    ramReadU32 c.cpu.external ProcessRun.lm.currentSlotAddr = 0 := by
  have cur := entry.initial.topology.1.2.2
  rw [entry.result.state] at cur
  exact cur

theorem FirstTrace.atUser (entry : FirstTrace w e sig model up i b ip sp j c)
    (hb : Booted pin w e model) (past : UserRun.TableFrame model b)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) : UserRun.AtUser w sig j 0 c :=
  entry.first.atUser entry.result (past.gdt (UserInstr.placeholder_boot hb))
    (by rw [entry.mxcsr]; exact mx)

end Kernel.Proofs.Registry
