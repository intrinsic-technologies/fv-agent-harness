import Kernel.Proofs.RegistryPublish
import Kernel.Proofs.NanoTimeSlotFrame
import Kernel.Proofs.SlotModelKernelPlan
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable Direct Direct.Schedule.UserReturn
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {b a c : PlatformState} {k i j : Nat} {o : StepObs} {q : Addr}
  {x y z : View} {ip sp fl ret : Addr} {s : Fin 16} {m n : Ram}

def schedulerBytes (p : Addr) : Prop :=
  BootPT.area p ∨ (roleBytes p ∨ fileBytes p) ∨ Window 0x62a9d8 4 p ∨ Window 0x20d1f0 4 p

omit [Kernel.Proofs.NetworkConfig] in
theorem scheduler_inputs (h : schedulerBytes q) : Inputs q := by
  rcases h with pt | files | flag | cur
  · exact Direct.Inputs.tables pt
  · have := loading_bounds (p := q) (files.elim Or.inl fun f => .inr (.inl f))
    exact SlotModel.Workspace.input (.inl (by omega))
  · unfold Window at flag
    exact SlotModel.Workspace.input (.inl (by omega))
  · unfold Window at cur
    exact SlotModel.Workspace.input (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem scheduler_frame (h : schedulerBytes q) (u : Fin 16) :
    SlotModel.Schedule.OutsideRestore u q ∧ ¬ Window 0x1220000 0x20000 q := by
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Schedule.stackTF Window
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  rcases h with pt | files | flag | cur
  · unfold BootPT.area at pt
    omega
  · have stack := service_stack (p := q) (.inr files)
    have mode := outside_context u (show loadingBytes q from
      files.elim Or.inl (fun hf => .inr (.inl hf)))
    unfold Window at stack
    unfold contextBytes Window at mode
    rw [RoleLoader.proc_nat] at mode
    omega
  · unfold Window at flag
    omega
  · unfold Window at cur
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scheduler_return (r : SlotModel.Schedule.Restored s ret x y)
    (p : SlotModel.Schedule.Popped (SlotModel.Schedule.flagsRam y.ram) z) :
    Frame schedulerBytes x.ram z.ram := by
  rw [p.ram]
  refine Frame.trans (r.frame.mono fun _ h => (scheduler_frame h s).1) ?_
  unfold SlotModel.Schedule.flagsRam
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro a ha lo hi
  have := (scheduler_frame ha 0).2
  unfold Window at this
  change 0x123ffe8 ≤ a.toNat at lo
  change a.toNat < 0x123fff0 at hi
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scheduler_service (hw : valid w)
    (hf : Frame schedulerBytes m n) (outside : Frame (SlotModel.NanoTime.outside w) m n) :
    Frame serviceBytes m n := by
  rintro p ((((pt | desc) | slots) | ist) | cells)
  · exact hf _ (.inl pt)
  · exact outside _ ⟨(Gdt.fixed hw desc).1,SlotModel.Workspace.descriptors desc⟩
  · obtain ⟨u,slot⟩ := slots
    exact outside _ (SlotModel.NanoTime.slot_outside hw u p slot)
  · refine outside _ ⟨(exception_fixed hw (.inr ist)).1,fun hit => ?_⟩
    have := hit.bounds
    unfold Window at ist
    omega
  · exact hf _ (.inr (.inl cells))

omit [Kernel.Proofs.NetworkConfig] in
theorem scheduler_key (hw : valid w) (outside : Frame (SlotModel.NanoTime.outside w) m n) :
    Frame keyBytes m n := by
  intro p hp
  refine outside _ ⟨(key_fixed hw hp).1,fun hit => ?_⟩
  have := key_bounds hp
  have := hit.bounds
  omega

structure Scheduled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (online : Bool) (k : Nat) (a : PlatformState) : Prop where
  ready : SlotModel.Ready w e a
  kernel : SlotModel.KernelState a
  state : traceWith e sig b k = a
  prior : Console.PreUser (traceWith e sig b) k
  service : ServiceInput a.cpu.external
  pages : KeyPages w online a.cpu.external
  status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) k online

theorem Scheduled.covered (h : Scheduled w e sig b online i a) : CoveredPrefix e sig b i :=
  fun k less gap => h.prior k less (gap_at_user gap)

theorem Scheduled.block (h : Scheduled w e sig b online i a)
    (path : Span e sig (SlotModel.KernelChecked w e sig) i a j c)
    (ready : SlotModel.Ready w e c) (kernel : SlotModel.KernelState c)
    (hf : Frame schedulerBytes a.cpu.external c.cpu.external) :
    Scheduled w e sig b online j c := by
  have checked := path.map (Q := SlotModel.Checked w e sig) fun _ _ _ _ _ r => r.checked
  have outside := SlotModel.NanoTime.checked_frame checked h.ready.free ready.free
  obtain ⟨_,next,atK⟩ := path.traced h.state h.covered
  refine ⟨ready,kernel,next,h.prior.through ?_,
    h.service.frame (scheduler_service h.ready.world hf outside),
    h.pages.frame (scheduler_key h.ready.world outside),
    slot_online h.status h.state h.covered h.ready path
      (.frame (hf.mono fun _ hp => .inr (.inr (.inl hp))))⟩
  intro k lo hi
  rw [(atK k lo hi).priv.1]
  decide

theorem Scheduled.initial_return (h : Scheduled w e sig b online i a)
    (handler : SlotModel.KernelHandler w e sig)
    (pc : a.cpu.RIP = 0x201fc1) (r12 : a.cpu.GPR[12] = SlotModel.Schedule.stride 0)
    (tf : a.cpu.GPR[3] = Schedule.stackTF) (rsp : a.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad a.cpu.external 0x123ff48 64 = 0x2071e4)
    (ctx : RoleLoader.Context a.cpu.external 0 ip sp) (ipLow : ip.toNat < 2^47)
    (spLow : sp.toNat < 2^47) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (cur : memLoad a.cpu.external 0x20d1f0 32 = 0) :
    Resume.PlanCost e sig (SlotModel.KernelChecked w e sig) 156 i a
      (fun j c => Scheduled w e sig b online j c ∧ SlotModel.Kept a c ∧
        SlotModel.DataKept a c ∧ c.cpu.RIP = 0x2071c6 ∧ c.cpu.GPR[0] = 0 ∧
        c.cpu.CR3 = c6iMetalLayout.slotPml4 0 ∧ memLoad c.cpu.external 0x20d1f0 32 = 0 ∧
        AtReturn (input e c) ip sp (SysTransition.sanitize 2) ∧
        ∃ y z, SlotModel.Schedule.Restored 0 0x2071e4 (view a) y ∧
          SlotModel.Schedule.Popped (SlotModel.Schedule.flagsRam y.ram) z ∧ Matches z (view c)) := by
  have cert := SlotModel.Schedule.initial_return (x := view a) pc r12 tf rsp rd ctx ipLow spLow
  apply (SlotModel.followKernel (i := i) handler h.ready h.kernel cert (.refl _)).history.weaken
  rintro j c ⟨path,_,ready,kernel,keep,data,z,⟨y,r,p,stack,zero⟩,mt⟩
  have hf : Frame schedulerBytes a.cpu.external c.cpu.external :=
    (scheduler_return r p).trans (mt.mem.mono fun _ => scheduler_inputs)
  have current : Inside schedulerBytes 0x20d1f0 4 :=
    ⟨by decide,by decide,fun _ lo hi => .inr (.inr (.inr ⟨lo,hi⟩))⟩
  have ax : c.cpu.GPR[0] = 0 := (congrArg (·[0]) mt.regs).trans zero
  have sp' : c.cpu.GPR[4] = 0x123ffd8 := (congrArg (·[4]) mt.regs).trans p.sp
  exact ⟨h.block path ready kernel hf,keep,data,mt.pc.trans p.pc,ax,keep.root.trans root,
    (hf.load (n := 32) current).trans cur,
    AtReturn.of_slot ready kernel.segments kernel.data (stack.frame mt.mem) sp' ipLow,
    y,z,r,p,mt⟩

end Kernel.Proofs.Registry
