import Kernel.Proofs.NicBarControlRun
import Kernel.Proofs.RunServicePreserves

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def AqByte (p : Addr) := ConfigBytes p ∨ EventPage p ∨ RunService.RxRegion p

def AqQuiet (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x _y : PlatformState) (o : StepObs) : Prop :=
  o.mmioWrites = [] ∧ ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
    (x.nic.cfg.dma = c6iMetalLayout.nicDma → Frame AqByte x.cpu.external m)

structure AqRun (h : Nat) (up : Bool) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  state : EventState h up y
  cfg : y.nic.cfg = x.nic.cfg
  same : persistent y.nic.dev = persistent x.nic.dev
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  mem : Frame ConfigBytes x.cpu.external y.cpu.external
  trace : Span e sig (fun _ => EventTrace) i x j y
  rx : Span e sig (RunService.Preserves e sig) i x j y

variable {w : InitialWorld} {cfg : Ena.Config} {e : PlatformEnv} {sig : SignalSchedule}
  {x y z : PlatformState} {i k j h : Nat} {up : Bool} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem AqByte.writable (dma : cfg.dma = c6iMetalLayout.nicDma) {p : Addr}
    (hp : AqByte p) : cfg.writable p := by
  rcases hp with reg|event|rx
  · exact ControlMem.writable dma (.inl reg)
  · exact ControlMem.writable dma (.inr (.inr event))
  · left
    rw [dma]
    exact RunService.region_dma rx

theorem AqQuiet.ofQuiet (q : NicExec.Quiet w e sig k x y o) : AqQuiet e sig k x y o := by
  obtain ⟨m,ret,mem⟩ := q.retired
  exact ⟨q.tracked.quiet.2.2,m,ret,fun dma => mem.mono fun _ hp => hp.writable dma⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AqRun.admin (a : AqRun h up e sig i x j y)
    (regs : AdminRegs x.nic.cfg x.cpu.external) : AdminRegs y.nic.cfg y.cpu.external := by
  rw [a.cfg]
  exact regs.keep a.mem

omit [Kernel.Proofs.NetworkConfig] in
theorem AqRun.aenq (a : AqRun h up e sig i x j y)
    (regs : AenqRegs x.nic.cfg x.cpu.external) : AenqRegs y.nic.cfg y.cpu.external := by
  rw [a.cfg]
  exact regs.keep a.mem

omit [Kernel.Proofs.NetworkConfig] in
theorem AqRun.next (a : AqRun h up e sig i x k y)
    (edge : Edge e sig k y z o) (quiet : AqQuiet e sig k y z o) :
    AqRun h up e sig i x (k+1) z := by
  obtain ⟨silent,m,ret,cpu⟩ := quiet
  have dma := a.state.dma
  have mem := cpu dma
  let u := e.nicInput (raiseSignal (sig k) y).stepNum
  let s := beginStep y.nic.cfg y.nic.dev m
  let t := eventSuffix s u
  have page : Frame EventPage y.cpu.external s.ram := mem.mono fun _ hp => .inr (.inl hp)
  have ring : EventRing s.nic s.ram h up := a.state.ring.transport rfl rfl rfl rfl page
  have regs : AenqRegs y.nic.cfg s.ram := a.state.aenq.keep (mem.mono fun _ => Or.inl)
  have suffix : EventResult s t h up := ring.suffix s u dma regs
  have prog : RxPost.Programmed s.nic := a.state.programmed
  have target : RxPost.Programmed t.nic :=
    prog.keep (by rw [suffix.nic]) (by rw [suffix.nic])
  have after : DmaRun.BootIdle t.nic := keepIdle a.state.idle suffix.same
  have tail : ControlTail t z o := by
    have raised := (raised_fields (sig k) y).1
    have ctrl := control_tail edge ret (by rw [raised]; exact dma)
    rw [raised,silent,List.foldl_nil,control_split] at ctrl
    have rd : readPhase s u = s := by
      have read : s.nic.ctrl.readRequest = none := a.state.idle.read
      simp only [readPhase,read]
    have aq : adminPhase s u = s := by
      have free : s.nic.ctrl.adminTail = none := a.state.idle.admin
      simp only [adminPhase,free]
    rw [rd,aq] at ctrl
    exact ctrl after.tail after.pending (.inl target)
  have same : persistent z.nic.dev = persistent t.nic := by
    have core := congrArg persistent tail.dev.same
    exact core
  have trace := tail.trace (x := y) (eventSuffix_edge s u dma regs) rfl rfl rfl page
  have credit : z.nic.dev.ctrl.credits = y.nic.dev.ctrl.credits :=
    (congrArg (fun v => v.ctrl.credits) tail.dev.same).trans
      (congrArg (fun v => v.ctrl.credits) suffix.nic)
  have kept : Frame ConfigBytes y.cpu.external z.cpu.external :=
    ((mem.mono fun _ hp => .inl hp).trans (suffix.kept.mono fun _ hp => .inl hp)).trans
      (tail.frame.mono fun _ hp => .inl hp)
  have reg : EgressRun.RegisterStep e sig k y z o := by
    refine ⟨?_,m,ret,mem.mono fun _ => Or.inl⟩
    rw [silent]
    intro _ hit
    contradiction
  have rx : RunService.Preserves e sig k y z o :=
    .ofIdle silent reg ⟨m,ret,mem.mono fun _ hp => .inr (.inr hp)⟩ a.state.idle.admin
  exact ⟨⟨by rw [tail.cfg]; exact dma,after.frame tail.dev,tail.ring suffix.ring,
    a.state.aenq.edge edge reg,tail.programmed target⟩,
    tail.cfg.trans a.cfg,same.trans (suffix.same.trans a.same),credit.trans a.credits,
    a.mem.trans kept,a.trace.snoc edge trace,a.rx.snoc edge rx⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem EventState.aq (state : EventState h up x) (path : Span e sig (AqQuiet e sig) i x j y) :
    AqRun h up e sig i x j y :=
  path.fold (AqRun h up e sig i x) ⟨state,rfl,rfl,rfl,.refl _,.zero _ _,.zero _ _⟩
    (fun _ _ _ _ run edge quiet => run.next edge quiet)

end Kernel.Proofs.Direct.NicBar
