import Kernel.Proofs.RunNmiLeaveReplay
import Kernel.Proofs.SlotModelLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay Schedule
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {s : BusCpu} {x : X86.State Ram} {e : PlatformEnv} {a b d : PlatformState}
variable {inst : Bindings}

structure Source (e : PlatformEnv) (a : PlatformState) : Prop where
  prepared : Prepared (bindAt e a) (input e a)
  code : Immutable a.cpu.external
  can : Canonical a.cpu.CR4 a.cpu.RIP
  vm : a.cpu.RFLAGS.extractLsb' 17 1 = 0
  seg : ∀ k : Bool, (if k = true then a.cpu.SS else a.cpu.DS).is_code.isSome ∧
    (if k = true then a.cpu.SS else a.cpu.DS).is_64bit_mode_data_segment.isSome

theorem Source.core (h : Source e a) (he : EnvValid c6iMetalLayout e) (tick : Addr) :
    SlotCore (mkStepBindings e.staticBindings tick) (enter (input e a)) := by
  have hc := h.prepared.access
  have m := hc.machine
  have map : Rooted a.cpu.external a.cpu.CR3 := ⟨hc.boot,hc.root⟩
  refine ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,⟨e,he,rfl,rfl⟩,m.cr4,m.nxe,
    m.lme,m.lma,m.cr3⟩,kcs_flat,rfl,rfl,(show Segment_Selector.RPL kcs.selector = 0 by decide),rfl,hc.debug,?_,
    map.frame (InterruptFrame.page_frame a.cpu (input e a).external),
    tempStack a.cpu.CPL h.prepared.accept.vec.stack⟩
  intro k
  cases k
  · exact h.seg false
  · change (tempSS a.cpu.CPL a.cpu.SS).is_code.isSome ∧
      (tempSS a.cpu.CPL a.cpu.SS).is_64bit_mode_data_segment.isSome
    unfold tempSS
    split <;> exact h.seg true

theorem Source.restore (h : Source e a) : Restore a.cpu (enter (input e a)) := by
  have v := h.prepared.accept.vec
  have tab := v.tables
  refine ⟨⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed.frame ?_⟩,
    Nmi.enter_saved e a,rfl,h.vm,v.vmx,rfl,h.can,Nmi.reg_stack (input e a)⟩
  apply (enter_frame e a).mono
  intro p hp hn
  rw [InterruptFrame.inside] at hn
  unfold Descriptors.Area at hp
  omega

theorem Source.handler (h : Source e a) (he : EnvValid c6iMetalLayout e) (tick : Addr) :
    HandlerInput (mkStepBindings e.staticBindings tick) a.cpu (enter (input e a)) := by
  letI : Bindings := mkStepBindings e.staticBindings tick
  let t := enter (input e a)
  have m := h.core he tick
  have f := m.machine.env.features t
  have q := h.prepared.accept
  have irq : IRQ.Allowed t := ⟨q.vec.single,q.vec.task,q.breakpt,q.busLock,.inl rfl⟩
  have fl := flags_clear a.cpu.RFLAGS
  refine ⟨⟨⟨m.cs,⟨m.machine.lme,m.machine.lma⟩,
    by rw [m.machine.cr4]; exact ⟨rfl,rfl⟩,⟨m.debug⟩,q.enable⟩,
    ⟨irq,q.vec.active,rfl,q.mov,q.vec.single,q.vec.task,q.breakpt,q.busLock,
      ⟨fl.1⟩,⟨fl.2.2.2.1⟩,rfl,rfl⟩,
    ⟨f _,f _,f _,f _,f _,f _⟩,m⟩,h.code.frame ?_,rfl,h.restore,InterruptBuffer.ordered he tick⟩
  apply (enter_frame e a).mono
  intro p hp hn
  rw [InterruptFrame.inside] at hn
  unfold imm inText inRO at hp
  omega

theorem HandlerInput.eventUpdate (h : HandlerInput inst x s)
    (blocked : s.Event_Blocked.NMI_BLOCKED = true)
    (masked : s.RFLAGS.extractLsb' 9 1 = 0) (ev : Asynchronous_Event_Type) (v : Int)
    (ok : ev = .Interrupt_Event ∨ ev = .NMI_Event) :
    HandlerInput inst x {s with Current_Event := ev, Interrupt_Vector := v} := by
  letI : Bindings := inst
  let t := {s with Current_Event := ev, Interrupt_Vector := v}
  have m : SlotCore inst t := SlotModel.event (s := s) h.armed.model ev v
  have f := m.machine.env.features t
  have q := h.armed.ready
  have c := h.armed.cpu
  have r := h.restore
  have tab := r.tables
  have irq : IRQ.Allowed t := ⟨q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,.inr
    (ok.imp (fun eq => ⟨eq,masked⟩) (fun eq => ⟨eq,blocked⟩))⟩
  exact ⟨⟨⟨c.cs,c.efer,c.cr4,c.debug,c.aet⟩,
    ⟨irq,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,q.repeatClear,q.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,m⟩,
    h.code,h.pc,⟨⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed⟩,
      r.saved,r.flags,r.vm,r.vmx,r.cs,r.can,r.sp⟩,h.ordered⟩

theorem HandlerInput.raise (h : HandlerInput inst x (input e d))
    (blocked : d.cpu.Event_Blocked.NMI_BLOCKED = true)
    (masked : d.cpu.RFLAGS.extractLsb' 9 1 = 0) (signal : Option AsyncSignal) :
    HandlerInput inst x (input e (raiseSignal signal d)) := by
  rcases signal with _ | (_ | v)
  · exact h
  · exact h.eventUpdate blocked masked .NMI_Event d.cpu.Interrupt_Vector (.inr rfl)
  · exact h.eventUpdate blocked masked .Interrupt_Event (Int.ofNat v.val) (.inl rfl)

theorem HandlerInput.beforeRaise (signal : Option AsyncSignal)
    (h : HandlerInput inst (raiseSignal signal b).cpu s) : HandlerInput inst b.cpu s := by
  rcases signal with _ | (_ | _) <;>
    exact ⟨h.armed,h.code,h.pc,⟨h.restore.tables,
      ⟨h.restore.saved.rip,h.restore.saved.cs,h.restore.saved.flags,
        h.restore.saved.rsp,h.restore.saved.ss⟩,
      h.restore.flags,h.restore.vm,h.restore.vmx,h.restore.cs,h.restore.can,h.restore.sp⟩,h.ordered⟩

theorem Source.nextInput (h : Source e a) (he : EnvValid c6iMetalLayout e)
    (cpu : d.cpu = {enter (input e a) with external := d.cpu.external})
    (frame : Frame Region (enter (input e a)).external.ram d.cpu.external)
    (signal : Option AsyncSignal) :
    HandlerInput (bindAt e (raiseSignal signal d)) a.cpu (input e (raiseSignal signal d)) := by
  have blocked : d.cpu.Event_Blocked.NMI_BLOCKED = true := by rw [cpu]; rfl
  have masked : d.cpu.RFLAGS.extractLsb' 9 1 = 0 := by rw [cpu]; exact enter_masked e a
  refine HandlerInput.raise ?_ blocked masked signal
  letI : Bindings := bindAt e (raiseSignal signal d)
  let t := enter (input e a)
  let u : Uart.Bus := ⟨d.cpu.external,e.uartStatus d.stepNum,[],[]⟩
  have eq : input e d = alternateInput t u t.traceEventsRev :=
    congrArg (fun y : X86.State Ram => {y with external := u}) cpu
  rw [eq]
  exact (h.handler he (raiseSignal signal d).tsc).region u t.traceEventsRev frame

end Kernel.Proofs.Direct.RunNmi
