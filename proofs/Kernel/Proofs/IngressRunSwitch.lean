import Kernel.Proofs.ScheduleRunTrapSwitch
import Kernel.Proofs.IngressRunCuts
import Kernel.Proofs.IngressRunPublic
import Kernel.Proofs.RunNmiTrapIngress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z a : PlatformState} {k : Nat} {I : Invariant}
  {t u v : BusCpu} {o : StepObs} {i : Option (Fin 16)} {ip sp fl value : Addr} {gs : Bool}

theorem Context.publicEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (bus : BusStep e (raiseSignal (sig k) x) v)
    (replay : PublicIssue e (raiseSignal (sig k) x) v)
    (free : v.Event_Blocked.NMI_BLOCKED = false)
    (stable : Frame Excluded (raiseSignal (sig k) x).cpu.external v.external.ram)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  apply ctx.splitFilter left right
  intro normal
  have same : CpuEq x y := normal.elim And.left And.left
  have eq := RunSecurity.bus_unique left bus
  subst t
  rw [(raised_fields (sig k) x).2.2.2.2.1] at stable
  exact ctx.twinAfter same left right (ctx.pair.twinOfReplay same stable right replay)
    (pre.frame stable) (.inl free)

omit [Kernel.Proofs.NetworkConfig] in
theorem switchPublic (cpu : @Schedule.Input (bindAt e a) (input e a))
    (pc : a.cpu.RIP = 0x2074ec) (vmx : a.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (src : a.cpu.GPR[7] = Schedule.root i) (target : Schedule.Installed a.cpu.external i) :
    PublicIssue e a (Schedule.switched e a i) := by
  intro m status agree
  letI : Bindings := bindAt e a
  let v : Uart.Bus := ⟨m,status,[],[]⟩
  have frame : Frame Support a.cpu.external m := fun p hp => agree p (support_public p hp)
  have alt := SlotModel.CpuInput.alternate cpu v frame
  have tr : Schedule.Installed m i := by
    cases i with
    | none => trivial
    | some s => exact SlotSupervisor.Branch.frame target (frame.mono fun _ h => .inr (.inl h))
  exact ⟨_,(Schedule.switch_step alt pc vmx i src tr).1,
    ⟨rfl,rfl,fun p hp => (agree p hp).symm⟩,fun _ _ => rfl,rfl⟩

theorem Context.switchedEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (act : Schedule.Switched w e sig k x z o i)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  let a := raiseSignal (sig k) x
  letI : Bindings := bindAt e a
  have h := act.control.ready.raise (sig k)
  have cpu := h.cpuInput act.control.clear
  have rf := raised_fields (sig k) x
  have pc := rf.2.2.2.2.2.1.trans act.pc
  have regs : a.cpu.GPR = x.cpu.GPR := congrArg View.regs (view_raise (sig k) x)
  have src : a.cpu.GPR[7] = Schedule.root i := by rw [regs,act.src]
  have target : Schedule.Installed a.cpu.external i := rf.2.2.2.2.1.symm ▸ act.target
  exact ctx.publicEffects pre (Schedule.switch_uniform cpu pc h.vmx src target).1
    (switchPublic cpu pc h.vmx src target) h.free (.refl _) left right

theorem Context.switchEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : Schedule.SwitchCheck w e sig i k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases step with kernel | act
  · exact ctx.splitFilter left right fun normal => RunNmi.kernelEffects kernel ctx normal pre left right
  · exact ctx.switchedEffects pre act left right

theorem Context.trapSwitchEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : Schedule.TrapSwitchCheck w e sig i k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases step with trap | act
  · exact ctx.splitFilter left right fun normal => RunNmi.trapEffects trap ctx normal pre left right
  · exact ctx.switchedEffects pre act left right

end Kernel.Proofs.Direct.RunIngress
