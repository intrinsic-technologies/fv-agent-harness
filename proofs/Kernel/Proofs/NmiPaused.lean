import Kernel.Proofs.NmiEnter
import Kernel.Proofs.NmiReturn

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000

open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
variable {w : InitialWorld} {e : PlatformEnv} {b d : PlatformState} {s : BusCpu}
variable {x : X86.State Ram}

def attach (s : BusCpu) (status : UInt8) : BusCpu :=
  {s with external := ⟨s.external.ram,status,[],[]⟩}

theorem Serviced.input_eq {t : BusCpu} (h : Serviced w e b t d) :
    input e d = attach t (e.uartStatus d.stepNum) := by
  unfold input busOf
  rw [h.cpu]
  rfl

structure Paused (e : PlatformEnv) (x : X86.State Ram) (s : BusCpu) : Prop where
  cpu : ∀ tick, letI : Bindings := mkStepBindings e.staticBindings tick
                CpuInput s
  context : Context s
  restore : Restore x s
  masked : s.RFLAGS.extractLsb' 9 1 = 0
  rip : s.RIP = 0x207290
  block : s.Event_Blocked.NMI_BLOCKED = true
  event : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event ∨
    s.Current_Event = .NMI_Event
  kernel : s.CS = kcs

theorem Paused.eventUpdate (p : Paused e x s) (ev : Asynchronous_Event_Type) (v : Int)
    (ok : ev = .Interrupt_Event ∨ ev = .NMI_Event) :
    Paused e x {s with Current_Event := ev, Interrupt_Vector := v} := by
  refine ⟨?_,p.context.event ev v,p.restore.same rfl rfl rfl,p.masked,p.rip,p.block,.inr ok,p.kernel⟩
  intro tick
  letI : Bindings := mkStepBindings e.staticBindings tick
  let t := {s with Current_Event := ev, Interrupt_Vector := v}
  have a := p.cpu tick
  have h := a.armed
  have q := h.ready
  have m : Core _ t := Core.event (s := s) (inst := mkStepBindings e.staticBindings tick) h.model ev v
  have f := m.machine.env.features t
  have irq : IRQ.Allowed t := ⟨q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,.inr
    (ok.imp (fun he => ⟨he,p.masked⟩) (fun he => ⟨he,p.block⟩))⟩
  exact ⟨⟨⟨h.cpu.cs,h.cpu.efer,h.cpu.cr4,h.cpu.debug,h.cpu.aet⟩,
    ⟨irq,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,q.repeatClear,q.msr⟩,
    ⟨f _,f _,f _,f _,f _,f _⟩,m⟩,a.code,a.present⟩

theorem Paused.raise (p : Paused e x (input e d)) (signal : Option AsyncSignal) :
    Paused e x (input e (raiseSignal signal d)) := by
  rcases signal with _ | (_ | v)
  · exact p
  · exact p.eventUpdate .NMI_Event d.cpu.Interrupt_Vector (.inr rfl)
  · exact p.eventUpdate .Interrupt_Event (Int.ofNat v.val) (.inl rfl)

theorem Paused.beforeRaise (signal : Option AsyncSignal)
    (p : Paused e (raiseSignal signal b).cpu s) : Paused e b.cpu s := by
  rcases signal with _ | (_ | _) <;>
    exact ⟨p.cpu,p.context,⟨⟨p.restore.saved.rip,p.restore.saved.cs,p.restore.saved.flags,
      p.restore.saved.rsp,p.restore.saved.ss⟩,p.restore.cs,p.restore.ss,p.restore.text,
      p.restore.flags,p.restore.sp⟩,p.masked,p.rip,p.block,p.event,p.kernel⟩

theorem enter_frame (e : PlatformEnv) (b : PlatformState) :
    Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p)
      b.cpu.external (enter (input e b)).external.ram := by
  rw [enter_bus]
  exact InterruptFrame.frame b.cpu (input e b).external

theorem enter_saved (e : PlatformEnv) (b : PlatformState) :
    InterruptFrame.Saved b.cpu (enter (input e b)).external.ram := by
  rw [enter_bus]
  exact InterruptFrame.saved b.cpu (input e b).external

theorem enter_core [inst : Bindings] (h : EntryCore inst s) (st : UInt8) :
    EntryCore inst (attach (enter s) st) := by
  have k := InterruptFrame.pushed_core h (image s)
  have m := k.machine
  exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    k.cs,k.priv,k.debug,k.seg,k.mapping,k.stack⟩

theorem enter_context (h : ContextAt e b) (st : UInt8) :
    Context (attach (enter (input e b)) st) := by
  have frame := enter_frame e b
  have tab := h.tables
  refine ⟨⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed.frame ?_⟩,
    (enter_saved e b).backed,h.ss,h.vmx,h.nt,h.vm⟩
  apply frame.mono
  intro p hp hn
  rw [InterruptFrame.inside] at hn
  unfold Descriptors.Area at hp
  omega

theorem reg_stack (s : BusCpu) : regRsp (enter s) = 0x1208fd8 := by
  change (Vector.set s.GPR 4 (0x1208fd8 : Addr))[4] = _
  simp

variable [Kernel.Proofs.NetworkConfig]

theorem enterImmutable (h : CpuBoundary w e b) :
    Immutable (enter (input e b)).external.ram := by
  apply h.code.frame
  apply (enter_frame e b).mono
  intro p hp hn
  rw [InterruptFrame.inside] at hn
  unfold imm inText inRO at hp
  omega

theorem enter_ready (h : CpuBoundary w e b) (st : UInt8) (tick : Addr) :
    letI : Bindings := mkStepBindings e.staticBindings tick
    CpuInput (attach (enter (input e b)) st) := by
  letI : Bindings := mkStepBindings e.staticBindings tick
  let t := attach (enter (input e b)) st
  have m : EntryCore _ t := enter_core (h.atTime tick) st
  have f := m.machine.env.features t
  have q := h.run
  have irq : IRQ.Allowed t := ⟨q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,.inl rfl⟩
  refine ⟨⟨⟨m.cs ▸ kcs_flat,⟨m.machine.lme,m.machine.lma⟩,
      by rw [m.machine.cr4]; exact ⟨rfl,rfl⟩,⟨m.debug⟩,h.aet⟩,
    ⟨irq,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
      rfl,rfl⟩,
    ⟨f _,f _,f _,f _,f _,f _⟩,m.flat⟩,(enterImmutable h).codeImage,?_⟩
  intro p hp
  change (peek (enter (input e b)).external.ram p).isSome
  rw [enter_frame e b p (Inputs.stable h.world hp).1]
  exact h.present _ hp

theorem paused (h : Boundary w e b) (ctx : ContextAt e b) (ip : inText b.cpu.RIP)
    (svc : Serviced w e b (enter (input e b)) d) : Paused e b.cpu (input e d) := by
  rw [svc.input_eq]
  refine ⟨enter_ready h.toCpuBoundary _,enter_context ctx _,⟨enter_saved e b,h.core.cs,ctx.ss,ip,?_,
    reg_stack (input e b)⟩,h.masked,rfl,rfl,.inl rfl,h.core.cs⟩
  change expectedNmiSavedRflags b.cpu = b.cpu.RFLAGS
  have rep : b.cpu.Repeat_String_Operation = false := h.run.repeatClear
  simp only [expectedNmiSavedRflags,rep,Bool.false_eq_true,ite_false]

end Kernel.Proofs.Direct.Nmi
