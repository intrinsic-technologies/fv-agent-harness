import Kernel.Proofs.SlotModelReturn
import Kernel.Proofs.UserRunDebug
import Kernel.Proofs.UserRunMemory
import Kernel.Proofs.SysTransitionRegisters

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.SlotModel.Entry
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SysTransition
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

structure Caller (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (a : PlatformState) : Prop where
  world : valid w
  env : EnvValid c6iMetalLayout e
  slot : UserState.OnSlot i a
  dispatch : UserRun.Dispatch (input e a)
  fetch : UserInstr.FullReady (UserRun.fetchInput (input e a))
  free : a.cpu.Event_Blocked.NMI_BLOCKED = false
  msr : a.cpu.«MSRLIST::In_Process» = false
  code : Immutable a.cpu.external
  present : Present a.cpu.external
  memory : UserRun.UserMemory a.cpu.external
  precise : Service.Precise w a
  dma : a.nic.cfg.dma = c6iMetalLayout.nicDma
  bar : a.nic.cfg.mmioBase = w.nicMmioBase

def ordinaryFields (s : RamState) : RamState :=
  {s with Current_Event := .No_Event
          Debug_Single_Step_Trap_Detected := false
          Debug_Task_Switch_Trap_Detected := false
          Debug_Breakpoint_Trap_Detected := false
          Debug_Bus_Lock_Trap_Detected := false}

structure Landed (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (b : PlatformState) : Prop where
  world : valid w
  code : Immutable b.cpu.external
  present : Present b.cpu.external
  run : Prelude.ExecutionReady (ordinaryFields b.cpu)
  aet : b.cpu.AET_EVENT_CTRL.ENABLE = 0
  masked : interruptFlag b.cpu = 0
  free : b.cpu.Event_Blocked.NMI_BLOCKED = false
  vmx : b.cpu.VMX_Operation_Mode = .Outside_VMX_Operation
  event : b.cpu.Current_Event = .No_Event ∨ b.cpu.Current_Event = .Interrupt_Event ∨
    b.cpu.Current_Event = .NMI_Event
  tables : DescriptorRead.Tables (input e b)
  nt : b.cpu.RFLAGS.extractLsb' 14 1 = 0
  vm : b.cpu.RFLAGS.extractLsb' 17 1 = 0
  precise : Service.Precise w b
  dma : b.nic.cfg.dma = c6iMetalLayout.nicDma
  bar : b.nic.cfg.mmioBase = w.nicMmioBase
  atTime : ∀ tick, Schedule.SlotCore (mkStepBindings e.staticBindings tick) (input e b)
  memory : UserRun.UserMemory b.cpu.external
  image : UserState.Image b.cpu.external
  system : UserState.System b.cpu
  root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i
  cs : b.cpu.CS = entryCS
  ss : b.cpu.SS = DescriptorRead.kss
  pc : b.cpu.RIP = 0x207070
  data : UserInstr.Segments b.cpu

variable {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {b a : PlatformState}
variable {n : Nat} {ip : Addr} {sig : SignalSchedule} {k : Nat} {t : BusCpu}

theorem Landed.core (h : Landed w e i b) :
    Schedule.SlotCore (bindAt e b) (input e b) := h.atTime b.tsc

theorem Landed.kernel (h : Landed w e i b) : KernelState b :=
  ⟨.inr h.cs,h.ss,h.data⟩

theorem Landed.ready (h : Landed w e i b)
    (quiet : UserFault.debugPending (input e b) = false) : Ready w e b := by
  have off : ∀ a b c d : Bool, (a or b or c or d) = false →
      a = false ∧ b = false ∧ c = false ∧ d = false := by decide
  obtain ⟨single,task,bp,lock⟩ := off _ _ _ _ quiet
  have q := h.run
  exact ⟨⟨h.world,h.code,h.present,
    ⟨q.event,q.active,q.sti,q.movss,single,task,bp,lock,q.tf,q.rf,q.repeatClear,q.msr⟩,
    h.aet,h.masked,h.free,h.vmx,h.event,h.tables,h.memory.nmi,h.nt,h.vm,h.precise,h.dma,h.bar⟩,
    h.atTime⟩

def decoded (s : BusCpu) (n : Nat) (ip : Addr) :=
  enter (finishDecoded false (afterFetches (UserRun.fetchInput s) n)) ip

def retiredCpu (s : BusCpu) (n : Nat) (ip : Addr) :=
  UserRun.clearShadow (decoded s n ip)

omit [Kernel.Proofs.NetworkConfig] in
theorem finish_debug (s : BusCpu) (n : Nat) (ip : Addr) :
    UserRun.normalExit s (decoded s n ip) = retiredCpu s n ip := by
  unfold UserRun.normalExit
  split
  · rfl
  · rename_i clear
    have mov := Bool.eq_false_iff.mpr clear
    have same : {s.Event_Blocked with MOVSS_BLOCKING := false} = s.Event_Blocked := by rw [← mov]
    change decoded s n ip = {decoded s n ip with
      Event_Blocked := {s.Event_Blocked with MOVSS_BLOCKING := false}}
    rw [same]
    rfl

theorem Caller.core (h : Caller w e i a) (n : Nat) (ip : Addr) :
    Schedule.SlotCore (bindAt e a) (retiredCpu (input e a) n ip) := by
  letI : Bindings := bindAt e a
  let s := finishDecoded false (afterFetches (UserRun.fetchInput (input e a)) n)
  have reg := h.slot.hardware h.env
  have m := reg.machine
  have t := reg.tables
  have hw : UserState.Hardware (bindAt e a) i s :=
    ⟨reg.root,⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
      reg.focus,⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,reg.flat,reg.cpl,reg.debug⟩
  have seg := h.fetch.segments
  have u := entryCore hw ⟨seg.dsCode,seg.dsData⟩ ip
  exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    u.cs,u.code,u.mode,u.rpl,u.priv,u.debug,u.seg,u.mapping,u.stack⟩

theorem Caller.serviced (h : Caller w e i a)
    (step : BusStep e a (retiredCpu (input e a) n ip)) :
    let c := (complete e a (retiredCpu (input e a) n ip)).1
    Landed w e i c ∧ Frame Inputs a.cpu.external c.cpu.external := by
  let t := retiredCpu (input e a) n ip
  let c := (complete e a t).1
  obtain ⟨frame,_,post⟩ := Service.precise (e := e) (t := t) h.world h.precise (.refl _)
  have region : Frame InterruptReplay.Region a.cpu.external c.cpu.external :=
    Nmi.liveRegion h.world frame
  have inputs : Frame Inputs a.cpu.external c.cpu.external :=
    region.mono fun _ hp => .inl (.inr (.inr hp))
  have pt : Frame BootPT.area a.cpu.external c.cpu.external :=
    region.mono fun _ hp => .inl (.inr (.inl hp))
  have keptRam : Frame UserState.Protected a.cpu.external c.cpu.external := by
    apply region.mono
    rintro _ (area | desc)
    · exact .inl (.inr (.inl area))
    · exact .inr (.inl desc)
  have im := h.slot.image.frame keptRam
  have reg := h.slot.tables e
  have fl := flags a.cpu.RFLAGS h.fetch.fields.vm
  have stores := UserRun.backing_after h.world step h.dma h.bar h.memory.trap h.memory.slots
    (fun _ hp => hp)
  have mem : UserRun.UserMemory c.cpu.external :=
    ⟨h.memory.holes.keep pt,h.memory.installed.frame (keptRam.mono fun _ hp =>
        UserFault.visible_protected (i := i) (.inr (.inr hp))),
      stores.1,h.memory.nmi.service h.world frame,stores.2⟩
  have core := (h.core n ip).transfer (inst := bindAt e a) (t := input e c) rfl pt
  have m := core.machine
  have all : ∀ tick, Schedule.SlotCore (mkStepBindings e.staticBindings tick) (input e c) :=
    fun _ => ⟨⟨m.toFirmware,⟨e,h.env,rfl,rfl⟩,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
      core.cs,core.code,core.mode,core.rpl,core.priv,core.debug,core.seg,core.mapping,core.stack⟩
  have sys : UserState.System c.cpu := h.slot.system.transfer
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨⟨h.world,Nmi.liveImmutable h.world h.code frame,Nmi.livePresent h.world h.present frame,
    ⟨rfl,h.slot.user.active,h.dispatch.sti,rfl,rfl,rfl,rfl,rfl,⟨fl.1⟩,⟨fl.2.1⟩,rfl,h.msr⟩,
    h.dispatch.aet,enter_masked (finishDecoded false (afterFetches (UserRun.fetchInput
      (input e a)) n)) ip,h.free,h.slot.user.vmx,h.dispatch.event,
    ⟨reg.gdtr,reg.idtr,reg.tr,reg.ldtr,im.installed⟩,fl.2.2.1,fl.2.2.2,post,h.dma,h.bar,
    all,mem,im,sys,h.slot.root,rfl,entrySS_of_high h.fetch.fields.high,rfl,
    h.fetch.segments.transfer rfl rfl rfl rfl⟩,inputs⟩

theorem Caller.retired (h : Caller w e i (raiseSignal (sig k) b))
    (cpu : t = enter (finishDecoded false
      (afterFetches (UserRun.fetchInput (input e (raiseSignal (sig k) b))) n)) ip)
    (r : UserRun.Retired w e sig k b i (UserRun.normalExit (input e (raiseSignal (sig k) b)) t)) :
    let a := raiseSignal (sig k) b
    let c := (complete e a (UserRun.normalExit (input e a) t)).1
    Landed w e i c ∧ c.cpu.GPR = savedRegs a.cpu ip ∧
      c.cpu.Debug_Single_Step_Trap_Detected =
        (UserRun.fetchInput (input e a)).Debug_Single_Step_Trap_Detected ∧
      Frame Inputs a.cpu.external c.cpu.external := by
  subst t
  let a := raiseSignal (sig k) b
  have step : BusStep e a (UserRun.normalExit (input e a) (decoded (input e a) n ip)) := r.step
  rw [finish_debug] at step
  dsimp only
  have eq : UserRun.normalExit (input e a)
      (enter (finishDecoded false (afterFetches (UserRun.fetchInput (input e a)) n)) ip) =
      retiredCpu (input e a) n ip := finish_debug _ _ _
  rw [eq]
  obtain ⟨landed,mem⟩ := h.serviced step
  exact ⟨landed,rfl,rfl,mem⟩

theorem Caller.clean (h : Caller w e i (raiseSignal (sig k) b))
    (r : UserRun.Retired w e sig k b i
      (UserRun.normalExit (input e (raiseSignal (sig k) b))
        (decoded (input e (raiseSignal (sig k) b)) n ip)))
    (single : (UserRun.fetchInput (input e (raiseSignal (sig k) b))).Debug_Single_Step_Trap_Detected
      = false)
    (task : (raiseSignal (sig k) b).cpu.Debug_Task_Switch_Trap_Detected = false)
    (bp : (raiseSignal (sig k) b).cpu.Debug_Breakpoint_Trap_Detected = false)
    (lock : (raiseSignal (sig k) b).cpu.Debug_Bus_Lock_Trap_Detected = false) :
    let a := raiseSignal (sig k) b
    let c := (complete e a (UserRun.normalExit (input e a) (decoded (input e a) n ip))).1
    Ready w e c ∧ KernelState c ∧ Landed w e i c ∧
      c.cpu.GPR = savedRegs a.cpu ip ∧ c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL ∧
      Frame Inputs a.cpu.external c.cpu.external := by
  let a := raiseSignal (sig k) b
  have step := r.step
  rw [finish_debug] at step
  obtain ⟨landed,frame⟩ := h.serviced step
  dsimp only
  rw [finish_debug]
  have ctl : a.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL := by
    unfold a
    rcases sig k with _ | (_ | _) <;> rfl
  refine ⟨landed.ready ?_,landed.kernel,landed,rfl,ctl,frame⟩
  change ((UserRun.fetchInput (input e a)).Debug_Single_Step_Trap_Detected or
    a.cpu.Debug_Task_Switch_Trap_Detected or a.cpu.Debug_Breakpoint_Trap_Detected or
    a.cpu.Debug_Bus_Lock_Trap_Detected) = false
  rw [single,task,bp,lock]
  rfl

end Kernel.Proofs.Direct.SlotModel.Entry
