import Kernel.Proofs.SlotModelService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Boundary (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop where
  world : valid w
  code : Immutable b.cpu.external
  present : Present b.cpu.external
  run : Prelude.ExecutionReady {b.cpu with Current_Event := .No_Event}
  aet : b.cpu.AET_EVENT_CTRL.ENABLE = 0
  masked : interruptFlag b.cpu = 0
  free : b.cpu.Event_Blocked.NMI_BLOCKED = false
  vmx : b.cpu.VMX_Operation_Mode = .Outside_VMX_Operation
  event : b.cpu.Current_Event = .No_Event ∨ b.cpu.Current_Event = .Interrupt_Event ∨
    b.cpu.Current_Event = .NMI_Event
  tables : DescriptorRead.Tables (input e b)
  backed : InterruptFrame.Backed b.cpu.external
  nt : b.cpu.RFLAGS.extractLsb' 14 1 = 0
  vm : b.cpu.RFLAGS.extractLsb' 17 1 = 0
  precise : Service.Precise w b
  dma : b.nic.cfg.dma = c6iMetalLayout.nicDma
  bar : b.nic.cfg.mmioBase = w.nicMmioBase

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c : PlatformState} {o : StepObs} {t : BusCpu} {eff : Effect}

theorem Boundary.ofLive (h : Live.Ready w e b) : Boundary w e b :=
  ⟨h.cpu.world,h.cpu.code,h.cpu.present,h.cpu.run,h.cpu.aet,h.cpu.masked,h.cpu.free,
   h.cpu.vmx,h.cpu.event,h.context.tables,h.context.backed,h.context.nt,h.context.vm,
   h.precise,h.dma,h.bar⟩

theorem Boundary.raise (h : Boundary w e b) (x : Option AsyncSignal) :
    Boundary w e (raiseSignal x b) := by
  have q := h.run
  have tab := h.tables
  rcases x with _ | (_ | v)
  · exact h
  · exact ⟨h.world,h.code,h.present,q,h.aet,h.masked,h.free,h.vmx,.inr (.inr rfl),
      ⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed⟩,
      h.backed,h.nt,h.vm,h.precise.raise (some .nmi),h.dma,h.bar⟩
  · exact ⟨h.world,h.code,h.present,
      ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
       q.repeatClear,q.msr⟩,h.aet,h.masked,h.free,h.vmx,.inr (.inl rfl),
      ⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed⟩,
      h.backed,h.nt,h.vm,h.precise.raise (some (.interrupt v)),h.dma,h.bar⟩

theorem Boundary.quiet (h : Boundary w e b) (clear : ¬ Resume.Pending b) :
    IRQ.Quiet (input e b) := by
  have he : b.cpu.Current_Event = .No_Event ∨ b.cpu.Current_Event = .Interrupt_Event :=
    h.event.imp_right (fun p => p.resolve_right clear)
  have q := h.run
  have irq : IRQ.Allowed (input e b) :=
    ⟨q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
     he.imp_right fun hh => .inl ⟨hh,h.masked⟩⟩
  exact ⟨irq,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
         q.repeatClear,q.msr⟩

theorem Issued.boundary (issue : Issued e b t eff) (h : Boundary w e b)
    (svc : Nmi.LiveServiced w e b t c o) : Boundary w e c := by
  have eq := issue.fixed svc
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨h.world,svc.immutable h.world (h.code.frame (issue.frame.mono fun _ => Workspace.code)),
    svc.present h.world ?_,?_,Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.aet,
    fi.trans h.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.vmx,?_,
    h.tables.transfer (t := input e c) eq (issue.descriptors h.world svc),
    h.backed.frame (issue.scratch h.world svc),
    (extractLsb'_rflags_of_fixedPart eq 14 (by decide) (by decide) (by decide)).trans h.nt,
    (extractLsb'_rflags_of_fixedPart eq 17 (by decide) (by decide) (by decide)).trans h.vm,
    svc.precise,svc.dma h.dma,svc.bar h.bar⟩
  · rw [issue.ram]
    exact eff.write.present h.present
  · exact executionReady_of_fixedPart h.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.event

theorem retire (h : Boundary w e b)
    (issue : Issued e (raiseSignal (sig i) b) t eff)
    (cs : (raiseSignal (sig i) b).cpu.CS.selector.extractLsb' 0 2 = 0)
    (priv : (raiseSignal (sig i) b).cpu.CPL = 0) :
    ∃ c o, Edge e sig i b c o ∧ Live.Tracked w e sig i b c o ∧
      Boundary w e c ∧ Matches (eff.apply (view b)) (view c) ∧
      Resume.Carries sig i b c ∧ Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o := by
  have ha := h.raise (sig i)
  have svc := issue.service ha.world ha.precise ha.dma ha.bar cs priv
  have post := issue.boundary ha svc
  have res := issue.result ha.world svc
  rw [view_raise] at res
  have edge : Edge e sig i b (complete e (raiseSignal (sig i) b) t).1
      (complete e (raiseSignal (sig i) b) t).2 := svc.exactStep
  have ev : (complete e (raiseSignal (sig i) b) t).1.cpu.Current_Event =
      (raiseSignal (sig i) b).cpu.Current_Event := congrArg (·.Current_Event) (issue.fixed svc)
  refine ⟨_,_,edge,⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    edge.timing.2.2.1,?_⟩,post,res,fun pending => ev.symm.trans pending,svc⟩
  · rw [← (raised_fields (sig i) b).2.2.2.2.1]
    exact svc.fixedFrame h.world (issue.frame.mono fun _ => Workspace.fixed h.world)
  · intro del
    exact Bool.noConfusion (post.free.symm.trans del.2)

end Kernel.Proofs.Direct.SlotModel
