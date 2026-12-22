import Kernel.Proofs.ScheduleRunControl
import Kernel.Proofs.ScheduleRunBases
import Kernel.Proofs.PrepMsrWrite

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

inductive BaseSite : Addr → Bool → Addr → Prop
  | fs (v : Addr) : BaseSite 0x207512 false v
  | gs : BaseSite 0x20751d true 0
  | prctl (v : Addr) : BaseSite 0x20752e false v

def afterBase (gs : Bool) (v : Addr) (s : BusCpu) :=
  finishStep (writeBase gs v (PrepMsr.prepared s 2))

variable {gs : Bool} {v pc : Addr} {a c : PlatformState} {s : BusCpu}
variable {e : PlatformEnv} {w : InitialWorld} {o : StepObs}

theorem BaseSite.encoded (h : BaseSite pc gs v) : Encoded pc [0x0f,0x30] := by
  cases h <;> decide +kernel

theorem base_hooks (sb : StaticPlatformBindings) (tsc : Addr) (s : BusCpu)
    (gs : Bool) (low : v.toNat < 2^47) :
    letI : Bindings := mkStepBindings sb tsc
    PrepMsr.Hooks s (baseIndex gs) v (writeBase gs v) := by
  letI : Bindings := mkStepBindings sb tsc
  have h := base_bindings sb tsc s gs v low
  exact ⟨h.1,h.2.1,h.2.2⟩

theorem base_step {sb : StaticPlatformBindings} {tsc : Addr}
    (h : @Input (mkStepBindings sb tsc) s) (site : BaseSite s.RIP gs v)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (idx : s.GPR[1].extractLsb' 0 32 = baseIndex gs)
    (data : baseValue s.GPR = v) (low : v.toNat < 2^47) :
    letI : Bindings := mkStepBindings sb tsc
    X86.Machine.step s = some (.next (afterBase gs v s)) := by
  letI : Bindings := mkStepBindings sb tsc
  refine PrepMsr.wrmsr_step_of_hooks s h.armed h.core.priv vmx idx data
    (base_hooks sb tsc _ gs low) (site.encoded.fetch h.code) site.encoded.low ?_ ?_
  · cases gs <;> exact in64BitMode_of_flatCode64 h.core.cs h.core.machine.lma
  · cases gs <;> exact h.armed.ready.repeatClear

theorem base_effect [inst : Bindings] (h : Input s) (gs : Bool) (v : Addr) :
    let t := afterBase gs v s
    t.RIP = s.RIP + 2 ∧ t.GPR = s.GPR ∧ t.RFLAGS = s.RFLAGS ∧
    t.CR3 = s.CR3 ∧ t.external = s.external ∧ t.traceEventsRev = s.traceEventsRev ∧
    t.FS = (if gs then s.FS else withBase s.FS v) ∧
    t.GS = (if gs then withBase s.GS v else s.GS) := by
  cases gs <;> exact ⟨advancePC h.armed.ready _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem SlotCore.setBase [inst : Bindings] (h : SlotCore inst s) (gs : Bool) (v : Addr) :
    SlotCore inst (afterBase gs v s) := by
  have m := h.machine
  cases gs <;> exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,
    m.lma,m.cr3⟩,h.cs,h.code,h.mode,h.rpl,h.priv,h.debug,h.seg,h.mapping,h.stack⟩

structure BaseAt (a : PlatformState) (gs : Bool) (v : Addr) : Prop where
  site : BaseSite a.cpu.RIP gs v
  index : a.cpu.GPR[1].extractLsb' 0 32 = baseIndex gs
  data : baseValue a.cpu.GPR = v
  low : v.toNat < 2^47

theorem BaseArgs.at_site {x y : View} (h : BaseArgs x pc gs v y) (site : BaseSite pc gs v)
    (low : v.toNat < 2^47) (actual : Matches y (view a)) : BaseAt a gs v := by
  have ip : a.cpu.RIP = pc := actual.pc.trans h.pc
  have regs : a.cpu.GPR = y.regs := actual.regs
  exact ⟨ip.symm ▸ site,by rw [regs,h.index],by rw [regs,h.value],low⟩

theorem BaseAt.uniform (h : BaseAt a gs v) (cpu : @Input (bindAt e a) (input e a))
    (vmx : a.cpu.VMX_Operation_Mode = .Outside_VMX_Operation) :
    InterruptReplay.Uniform e a (afterBase gs v (input e a)) := by
  letI : Bindings := bindAt e a
  have actual : BusStep e a (afterBase gs v (input e a)) :=
    base_step (sb := e.staticBindings) (tsc := a.tsc) cpu h.site vmx h.index h.data h.low
  refine InterruptReplay.leaveUniform actual (base_effect cpu gs v).2.2.2.2.1 ?_
  intro m st hf
  have alt := cpu.onRegion ⟨m,st,[],[]⟩ hf
  refine ⟨_,base_step (sb := e.staticBindings) (tsc := a.tsc) alt h.site vmx h.index h.data h.low,
    (base_effect alt gs v).2.2.2.2.1,?_⟩
  cases gs <;> rfl

variable [Kernel.Proofs.NetworkConfig]

theorem BaseAt.service (h : BaseAt a gs v) (ready : SlotModel.Ready w e a)
    (clear : ¬Resume.Pending a) :
    let t := afterBase gs v (input e a)
    Nmi.LiveServiced w e a t (complete e a t).1 (complete e a t).2 := by
  letI : Bindings := bindAt e a
  have cpu := ready.cpuInput clear
  have out := base_effect cpu gs v
  have bus := out.2.2.2.2.1
  exact SlotModel.liveService ready.world ready.precise ready.dma ready.bar
    (h.uniform cpu ready.vmx) ready.core.rpl (.inl (ready.core.setBase gs v).priv)
    (by rw [bus]; exact Frame.refl _) (by rw [bus]; rfl) (by rw [out.2.2.2.2.2.1]; exact .same)

theorem base_ready (h : SlotModel.Ready w e a)
    (svc : Nmi.LiveServiced w e a (afterBase gs v (input e a)) c o) :
    SlotModel.Ready w e c := by
  refine controls_ready h svc ?_ ?_ ?_
  · cases gs <;> rfl
  · cases gs <;> rfl
  · intro tick
    letI : Bindings := mkStepBindings e.staticBindings tick
    exact (h.atTime tick).setBase gs v

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.SlotModel.Schedule
slot_rule Schedule.ip2074fa
slot_rule Schedule.ip207504
slot_rule Schedule.ip207509
slot_rule Schedule.ip20750b
slot_rule Schedule.ip20750e
slot_rule Schedule.ip207514
slot_rule Schedule.ip207519
slot_rule Schedule.ip20751b
slot_rule Schedule.ip207520
slot_rule Schedule.ip207525
slot_rule Schedule.ip207527
slot_rule Schedule.ip20752a
slot_rule Schedule.zero_ax
slot_rule Schedule.fs_args
slot_rule Schedule.gs_args
end Kernel.Proofs.Direct.SlotModel.Schedule
