import Kernel.Proofs.ConsoleRunEdge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i j k n : Nat} {b₀ b a c : PlatformState} {o : StepObs} {Q : View → Prop}

theorem quiet_root (h : NicExec.Quiet w e sig k a c o) : c.cpu.CR3 = a.cpu.CR3 := by
  cases h with
  | issue _ step =>
    obtain ⟨t,issue,svc⟩ := step.service
    have root : t.CR3 = (raiseSignal (sig k) a).cpu.CR3 :=
      congrArg (·.CR3) issue.raw.fixed
    rw [svc.cpu]
    exact root.trans (raised_fields (sig k) a).2.2.2.2.2.2.2.1
  | enter _ trip => exact (Nmi.liveRetained trip.enter).sys.2.1
  | @leave _ x _ _ _ _ trip =>
    have sys : SystemRegistersEq x.cpu c.cpu :=
      trip.trip.restore.resumes.2.2.2.2.2.2.2.2.2.2.2
    exact sys.2.1.trans (Nmi.liveRetained trip.enter).sys.2.1.symm

def BusArea (p : Addr) : Prop := BootPT.area p ∨ UartMemory p

omit [Kernel.Proofs.NetworkConfig] in
theorem bus_stable (hw : valid w) (p : Addr) (hp : BusArea p) : Resume.StableByte w p :=
  hp.elim (fun table => Inputs.stable hw (Direct.Inputs.tables table)) (uart_stable hw p)

theorem Position.through (h : Position w e sig b₀ i b)
    (path : Span e sig (NicExec.Quiet w e sig) i b j c) (ready : Live.Ready w e c)
    (frame : Frame BusArea b.cpu.external c.cpu.external) :
    Position w e sig b₀ j c ∧ i ≤ j ∧ Silent (obsWith e sig b₀) i j ∧
      latchBit c.cpu.external = latchBit b.cpu.external := by
  have old := h.map.alternate (input e c).external (frame.mono fun _ => Or.inl)
    (frame.mono fun _ => Or.inr)
  have inv := path.fold (fun k a =>
      a.stepNum = k ∧ a.tsc = e.clock.sample k ∧ a.cpu.CR3 = b.cpu.CR3)
    ⟨h.index,h.clock,rfl⟩ (by
      intro k a y o x edge q
      have time := edge.clock x.1 x.2.1
      exact ⟨time.1,time.2,(quiet_root q).trans x.2.2⟩)
  obtain ⟨cov,atJ,checked⟩ := path.traced h.atIndex h.covered
  obtain ⟨lo,silent⟩ := Silent.ofSpan path h.atIndex h.covered (fun _ q => q.tracked.uart)
  refine ⟨⟨ready,⟨inv.2.2.trans old.root,old.boot,old.slots,old.page⟩,cov,atJ,
    inv.1,inv.2.1,h.prior.through ?_⟩,lo,silent,latch_frame (frame.mono fun _ => Or.inr)⟩
  intro k hk lt
  rw [(checked k hk lt).ring]
  decide

structure Followed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (i : Nat) (b : PlatformState) (Q : View → Prop)
    (j : Nat) (c : PlatformState) : Prop where
  pos : Position w e sig b₀ j c
  le : i ≤ j
  silent : Silent (obsWith e sig b₀) i j
  latch : latchBit c.cpu.external = latchBit b.cpu.external
  final : ∃ y, Q y ∧ Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external

theorem Position.follow (h : Position w e sig b₀ i b) (he : EnvValid c6iMetalLayout e)
    (cert : NicExec.GuardCert n (view b) Q)
    (keep : ∀ y, Q y → Frame BusArea b.cpu.external y.ram) :
    Resume.PlanCost e sig (ReportStep dest w e sig b₀) n i b (Followed w e sig b₀ i b Q) := by
  have steps := NicExec.followGuard (sig := sig) (i := i) he h.ready cert
  apply (steps.history.map (Q := ReportStep dest w e sig b₀)
    (fun _ _ _ _ _ q => Or.inl q)).weaken
  rintro j c ⟨path,_,ready,y,post,mt,frame⟩
  have bus := (keep y post).trans (frame.mono (bus_stable h.ready.cpu.world))
  obtain ⟨pos,le,silent,latch⟩ := h.through (path.map (fun _ _ _ _ _ q => q.1)) ready bus
  exact ⟨pos,le,silent,latch,y,post,mt,frame⟩

theorem Followed.unchanged (h : Followed w e sig b₀ i b Q j c)
    (mem : ∀ y, Q y → y.ram = b.cpu.external) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  obtain ⟨y,hy,_,frame⟩ := h.final
  rw [mem y hy] at frame
  exact frame

theorem Followed.ready (h : Followed w e sig b₀ i b Q j c) {mask : UInt8}
    (ready : uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) i mask) :
    uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) j mask :=
  ready_through ready h.le h.silent

end Kernel.Proofs.Direct.Console
