import Kernel.Proofs.ScheduleRunLive
import Kernel.Proofs.SlotModelLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState} {o : StepObs}
variable {t : BusCpu} {i : Option (Fin 16)} {sig : SignalSchedule} {k : Nat}

def controlImage {σ : Type} (s : X86.State σ) (u : BusCpu) : X86.State σ :=
  {s with CR3 := u.CR3, DS := u.DS, ES := u.ES, FS := u.FS, GS := u.GS}

theorem controls_run (h : SlotModel.Ready w e a) (t : BusCpu) :
    Prelude.ExecutionReady {(controlImage a.cpu t) with Current_Event := .No_Event} :=
  let q := h.run
  ⟨q.event,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
    q.tf,q.rf,q.repeatClear,q.msr⟩

theorem controls_ready (h : SlotModel.Ready w e a) (svc : Nmi.LiveServiced w e a t c o)
    (bus : t.external = (input e a).external)
    (eq : fixedPart t = fixedPart (controlImage a.cpu t))
    (core : ∀ tick, SlotCore (mkStepBindings e.staticBindings tick) t) :
    SlotModel.Ready w e c := by
  have post : fixedPart c.cpu = fixedPart (controlImage a.cpu t) := by rw [svc.cpu]; exact eq
  have ev : c.cpu.Current_Event = a.cpu.Current_Event := congrArg (·.Current_Event) post
  have masked : interruptFlag c.cpu = interruptFlag a.cpu :=
    extractLsb'_rflags_of_fixedPart post 9 (by decide) (by decide) (by decide)
  have region : Frame InterruptReplay.Region a.cpu.external c.cpu.external := by
    have f := svc.region h.world
    rw [bus] at f
    exact f
  have tab := h.tables
  have desc : DescriptorRead.Tables (controlImage (input e a) t) :=
    ⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed⟩
  refine ⟨⟨h.world,svc.immutable h.world ?_,svc.present h.world ?_,?_,
    Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) post) h.aet,
    masked.trans h.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) post) h.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) post) h.vmx,?_,
    desc.transfer (t := input e c) post (region.mono fun _ p => .inr (.inl p)),
    h.backed.frame (region.mono fun _ p => .inr (.inr p)),
    (extractLsb'_rflags_of_fixedPart post 14 (by decide) (by decide) (by decide)).trans h.nt,
    (extractLsb'_rflags_of_fixedPart post 17 (by decide) (by decide) (by decide)).trans h.vm,
    svc.precise,svc.dma h.dma,svc.bar h.bar⟩,?_⟩
  · rw [bus]; exact h.code
  · rw [bus]; exact h.present
  · exact executionReady_of_fixedPart (controls_run h t)
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) post)
  · rw [ev]; exact h.event
  · intro tick
    letI : Bindings := mkStepBindings e.staticBindings tick
    refine (core tick).transfer ?_ ((svc.region h.world).mono fun _ p => .inl (.inr (.inl p)))
    unfold input busOf
    rw [svc.cpu]
    rfl

theorem switched_ready (h : SlotModel.Ready w e a) (target : Installed a.cpu.external i)
    (svc : Nmi.LiveServiced w e a (switched e a i) c o) : SlotModel.Ready w e c := by
  refine controls_ready h svc rfl ?_ ?_
  · unfold switched afterWriteCr3
    rw [finishDecoded_of_clear false { transferInput (input e a) 3 with CR3 := root i }
      h.run.repeatClear]
    rfl
  · intro tick
    letI : Bindings := mkStepBindings e.staticBindings tick
    exact (h.atTime tick).switchRoot i target

theorem switch_live (h : SlotModel.Ready w e b) (clear : ¬Resume.Pending (raiseSignal (sig k) b))
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root i)
    (target : Installed b.cpu.external i) :
    let a := raiseSignal (sig k) b
    let t := switched e a i
    let c := (complete e a t).1
    let o := (complete e a t).2
    Edge e sig k b c o ∧ Live.Tracked w e sig k b c o ∧ SlotModel.Ready w e c ∧
      Resume.Carries sig k b c ∧ Frame InterruptReplay.Region b.cpu.external c.cpu.external ∧
      c.cpu.RIP = 0x2074ef ∧ c.cpu.GPR = b.cpu.GPR ∧ c.cpu.RFLAGS = b.cpu.RFLAGS ∧
      c.cpu.CR3 = root i ∧ c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = i ∧ storesAt e a = [] := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have ha := h.raise (sig k)
  have cpu := ha.cpuInput clear
  have rf := raised_fields (sig k) b
  have arg : a.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have tr : Installed a.cpu.external i := rf.2.2.2.2.1.symm ▸ target
  have loc := rf.2.2.2.2.2.1.trans pc
  have source : a.cpu.GPR[7] = root i := by rw [arg,src]
  have svc := switch_service h.world ha.precise ha.dma ha.bar cpu loc ha.vmx source tr
  obtain ⟨track,carry,cr,sel,frame⟩ := switch_tracked (b := b) (sig := sig) (k := k) h.world svc
  have step := switch_step cpu loc ha.vmx i source tr
  exact ⟨svc.exactStep,track,switched_ready ha tr svc,carry,frame,step.2.2.1,arg,
    rf.2.2.2.2.2.2.2.2.2,cr,sel,InterruptReplay.leave_stores (switch_uniform cpu loc ha.vmx source tr).1 rfl⟩

end Kernel.Proofs.Direct.Schedule
