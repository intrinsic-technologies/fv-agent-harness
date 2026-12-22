import Kernel.Proofs.NicBarControlTrigger
import Kernel.Proofs.NicBarAenqHead
import Kernel.Proofs.NicBarDisabled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {w : InitialWorld} {x y z : PlatformState} {o : StepObs}
  {e : PlatformEnv} {sig : SignalSchedule} {h i k j : Nat} {up : Bool}
  {dest : Addr} {src : Source}

structure ControlRun (h : Nat) (up : Bool) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  state : EventState h up y
  cfg : y.nic.cfg = x.nic.cfg
  same : persistent y.nic.dev = persistent x.nic.dev
  mem : Frame adminMemory x.cpu.external y.cpu.external
  path : Span e sig (fun _ => ControlStep h up) i x j y

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlRun.start (state : EventState h up x) : ControlRun h up e sig i x i x :=
  ⟨state,rfl,rfl,.refl _,.zero _ _⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlRun.next (a : ControlRun h up e sig i x k y)
    (edge : Edge e sig k y z o) (step : ControlStep h up y z o) :
    ControlRun h up e sig i x (k+1) z :=
  ⟨step.state,step.cfg.trans a.cfg,step.same.trans a.same,a.mem.trans step.mem,
    a.path.snoc edge step⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlRun.trans (a : ControlRun h up e sig i x k y)
    (c : ControlRun h up e sig k y j z) : ControlRun h up e sig i x j z :=
  ⟨c.state,c.cfg.trans a.cfg,c.same.trans a.same,a.mem.trans c.mem,a.path.trans c.path⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlRun.edges (a : ControlRun h up e sig i x j y) :
    Span e sig ControlEdge i x j y :=
  a.path.map fun _ _ _ _ _ step => ⟨h,up,step⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlRun.trace (a : ControlRun h up e sig i x j y) :
    Span e sig (fun _ => EventTrace) i x j y :=
  a.path.map fun _ _ _ _ _ step => step.trace

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlRun.admin (a : ControlRun h up e sig i x j y)
    (regs : AdminRegs x.nic.cfg x.cpu.external) : AdminRegs y.nic.cfg y.cpu.external := by
  rw [a.cfg]
  exact regs.keep (a.mem.mono fun _ => Or.inl)

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlRun.aenq (a : ControlRun h up e sig i x j y)
    (regs : AenqRegs x.nic.cfg x.cpu.external) : AenqRegs y.nic.cfg y.cpu.external := by
  rw [a.cfg]
  exact regs.keep (a.mem.mono fun _ => Or.inl)

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlMem.writable (dma : cfg.dma = c6iMetalLayout.nicDma) {p : Addr}
    (hit : ControlMem p) : cfg.writable p := by
  rcases hit with regs|device
  · right
    unfold Config.bar0Range
    rw [Service.bar_base]
    change 0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000
    unfold ConfigBytes Window at regs
    omega
  · left
    rw [dma]
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    unfold EventPage Window at device
    omega

def ControlQuiet (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x _y : PlatformState) (o : StepObs) : Prop :=
  o.mmioWrites = [] ∧ ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
    (x.nic.cfg.dma = c6iMetalLayout.nicDma → Frame ControlMem x.cpu.external m)

theorem ControlQuiet.ofQuiet (q : NicExec.Quiet w e sig k x y o) : ControlQuiet e sig k x y o := by
  obtain ⟨m,ret,mem⟩ := q.retired
  exact ⟨q.tracked.quiet.2.2,m,ret,fun dma => mem.mono fun _ hit => hit.writable dma⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem EventState.through (state : EventState h up x) (path : Span e sig (ControlQuiet e sig) i x j y) :
    ControlRun h up e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits := by
  refine path.fold (fun k z => ControlRun h up e sig i x k z ∧
    z.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) ⟨.start state,rfl⟩ ?_
  rintro k a c obs ⟨prev,credit⟩ edge ⟨idle,m,ret,fr⟩
  obtain ⟨step,same⟩ := prev.state.quiet edge ret idle (fr prev.state.dma)
  exact ⟨prev.next edge step,same.trans credit⟩

theorem EventState.throughQuiet (state : EventState h up x)
    (path : Span e sig (NicExec.Quiet w e sig) i x j y) :
    ControlRun h up e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits :=
  state.through (path.map fun _ _ _ _ _ q => .ofQuiet q)

theorem Credit.control (credit : Credit w e sig dest src h i x j y) (state : EventState h up x)
    (active : x.nic.dev.resetting = false)
    (groups : x.nic.dev.ctrl.groups ≠ 0 ∨ x.nic.dev.ctrl.disabled = true)
    (bounded : h+16 < 0xffffffff) :
    ControlRun h up e sig i x j y ∧ y.nic.dev.ctrl.credits = h+16 := by
  obtain ⟨l,a,obs,rfl,path,ret,event⟩ := credit.observed
  have before := (state.throughQuiet (w := w) (path.map fun _ _ _ _ _ irq => irq.quiet)).1
  have run : a.nic.dev.resetting = false := (congrArg Ena.Device.resetting before.same).trans active
  have enabled : a.nic.dev.ctrl.groups ≠ 0 ∨ a.nic.dev.ctrl.disabled = true := by
    have g : a.nic.dev.ctrl.groups = x.nic.dev.ctrl.groups :=
      congrArg (fun d => d.ctrl.groups) before.same
    have d : a.nic.dev.ctrl.disabled = x.nic.dev.ctrl.disabled :=
      congrArg (fun d => d.ctrl.disabled) before.same
    rw [g,d]
    exact groups
  obtain ⟨step,paid⟩ := before.state.credit ret.edge ret.ram event
    (control_store _ _ (by unfold OtherWord; decide)) run enabled
    (by change (h+16)%4294967296 = _; omega)
  exact ⟨before.next ret.edge step,paid⟩

end Kernel.Proofs.Direct.NicBar
