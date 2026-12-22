import Kernel.Proofs.RunNmiKernelTrip
import Kernel.Proofs.SlotModelPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay Schedule
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {a b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {i : Nat} {o r : StepObs} {n : Bool}
variable {x : X86.State Ram} {s : BusCpu} {inst : Bindings}

omit [Kernel.Proofs.NetworkConfig] in
theorem returnCore (m : SlotCore inst s) (he : EnvValid c6iMetalLayout e)
    (tick : Addr) (x : X86.State Ram) (n : Bool) :
    SlotCore (mkStepBindings e.staticBindings tick) (kernelLeave n x s) := by
  have k := m.machine
  have rpl : Segment_Selector.RPL kcs.selector = 0 := by decide
  cases n
  · refine ⟨⟨⟨k.cr0,k.pat,k.deft,k.fixed,k.base,k.mask⟩,⟨e,he,rfl,rfl⟩,k.cr4,k.nxe,
      k.lme,k.lma,k.cr3⟩,kcs_flat,rfl,rfl,rpl,rfl,m.debug,?_,m.mapping,rfl⟩
    intro v
    cases v
    · exact m.seg false
    · exact ⟨rfl,rfl⟩
  · refine ⟨⟨⟨k.cr0,k.pat,k.deft,k.fixed,k.base,k.mask⟩,⟨e,he,rfl,rfl⟩,k.cr4,k.nxe,
      k.lme,k.lma,k.cr3⟩,kcs_flat,rfl,rfl,rpl,rfl,m.debug,?_,m.mapping,m.stack⟩
    intro v
    cases v
    · exact m.seg false
    · exact m.seg true

namespace KernelTrip
variable (h : KernelTrip n w e sig i b d c o r)
include h

theorem handler : let y := raiseSignal (sig (i+1)) d
    HandlerInput (bindAt e y) b.cpu (input e y) :=
  KernelReturn.handler h.returning

theorem atTime (hw : valid w) (he : EnvValid c6iMetalLayout e) (tick : Addr) :
    SlotCore (mkStepBindings e.staticBindings tick) (input e c) := by
  let y := raiseSignal (sig (i+1)) d
  letI : Bindings := bindAt e y
  have m : SlotCore (bindAt e y) (input e y) := h.handler.armed.model
  have t : SlotCore (mkStepBindings e.staticBindings tick) (restoreCpu n e sig i b d) :=
    returnCore m he tick _ _
  rw [h.leave.input_eq]
  exact t.transfer (inst := mkStepBindings e.staticBindings tick) rfl ((h.leave.region hw).mono fun _ hp => .inl (.inr (.inl hp)))

theorem present (hw : valid w) (p : Present b.cpu.external) : Present c.cpu.external := by
  intro a ha
  rw [h.trip.restore.frame a (Inputs.stable hw ha)]
  exact p a ha

theorem immutable (hw : valid w) : Immutable c.cpu.external := by
  apply h.leave.immutable hw
  unfold restoreCpu
  rw [kernelLeave_bus]
  exact h.handler.code

theorem tables (hw : valid w) : Tables (input e c) := by
  apply h.leave.tables hw
  have t := h.handler.restore.tables
  cases n <;> exact ⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩

theorem backed (hw : valid w) : InterruptFrame.Backed c.cpu.external := by
  apply h.leave.backed hw
  unfold restoreCpu
  rw [kernelLeave_bus]
  exact h.handler.restore.saved.backed

theorem vmx : c.cpu.VMX_Operation_Mode = .Outside_VMX_Operation := by
  rw [h.leave.cpu]
  cases n <;> exact h.handler.restore.vmx

theorem aet : c.cpu.AET_EVENT_CTRL.ENABLE = 0 := by
  rw [h.leave.cpu]
  letI : Bindings := bindAt e (raiseSignal (sig (i+1)) d)
  cases n <;> exact h.handler.armed.cpu.aet

theorem run (tf : Prelude.RFLAGS.TrapFlagClear c.cpu.RFLAGS)
    (rf : Prelude.RFLAGS.ResumeFlagClear c.cpu.RFLAGS) :
    Prelude.ExecutionReady {c.cpu with Current_Event := .No_Event} := by
  letI : Bindings := bindAt e (raiseSignal (sig (i+1)) d)
  have q := h.handler.armed.ready
  rw [h.leave.cpu] at tf rf ⊢
  cases n <;> exact ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
    tf,rf,q.repeatClear,q.msr⟩

theorem flagsEq (rep : b.cpu.Repeat_String_Operation = false) : c.cpu.RFLAGS = b.cpu.RFLAGS := by
  rw [h.savedFlags,expectedNmiSavedRflags,rep]
  rfl

theorem ready (he : EnvValid c6iMetalLayout e) (pre : SlotModel.Ready w e b) :
    SlotModel.Ready w e c := by
  have hw := pre.world
  have flags := h.flagsEq pre.run.repeatClear
  refine ⟨⟨hw,h.immutable hw,h.present hw pre.present,h.run ?_ ?_,h.aet,?_,
    h.trip.restore.unblocked,h.vmx,h.event,h.tables hw,h.backed hw,?_,?_,h.leave.precise,
    by rw [h.cfg,pre.dma],by rw [h.cfg,pre.bar]⟩,h.atTime hw he⟩
  · rw [flags]; exact pre.run.tf
  · rw [flags]; exact pre.run.rf
  · rw [interruptFlag,flags]; exact pre.masked
  · rw [flags]; exact pre.nt
  · rw [flags]; exact pre.vm
end KernelTrip

structure SlotRoundTrip (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop extends
    KernelTrip false w e sig i b d c o r where
  ready : SlotModel.Ready w e c
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  ss : c.cpu.SS = kss
  matchesView : SlotModel.Matches (view b) (view c)

structure NullRoundTrip (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop extends
    KernelTrip true w e sig i b d c o r where
  ready : SlotModel.Ready w e c
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  ss : c.cpu.SS = b.cpu.SS
  matchesView : SlotModel.Matches (view b) (view c)

theorem slotRoundTrip (he : EnvValid c6iMetalLayout e) (h : SlotModel.Ready w e b)
    (seg : SlotModel.Segments b) (ip : inText b.cpu.RIP) (go : Resume.Eligible sig i b) :
    ∃ d c o r, SlotRoundTrip w e sig i b d c o r := by
  have g := KernelEntry.slot h seg
  obtain ⟨d,c,o,r,p⟩ := kernelTrip h.world he (kernelSource h g ip go) g h.precise h.dma h.bar go
  have ready := p.ready he h
  exact ⟨d,c,o,r,p,ready,p.flagsEq h.run.repeatClear,p.stack,
    (SlotModel.Kept.resume h ready p.trip p.mx).2⟩

theorem nullRoundTrip (he : EnvValid c6iMetalLayout e) (h : SlotModel.Ready w e b)
    (cs : b.cpu.CS = kcs) {old : Segment} (ss : b.cpu.SS = nullDataSegment old)
    (ip : inText b.cpu.RIP) (go : Resume.Eligible sig i b) :
    ∃ d c o r, NullRoundTrip w e sig i b d c o r := by
  have g := KernelEntry.trap h cs ss
  obtain ⟨d,c,o,r,p⟩ := kernelTrip h.world he (kernelSource h g ip go) g h.precise h.dma h.bar go
  have ready := p.ready he h
  exact ⟨d,c,o,r,p,ready,p.flagsEq h.run.repeatClear,p.stack,
    (SlotModel.Kept.resume h ready p.trip p.mx).2⟩

theorem SlotRoundTrip.pause (p : SlotRoundTrip w e sig i b d c o r) :
    SlotModel.Pause w e sig i b d c o r :=
  ⟨p.trip,p.trackedEnter,p.trackedLeave,p.ready,.kernel p.cs p.ss,p.mx,p.consumes⟩

end Kernel.Proofs.Direct.RunNmi
