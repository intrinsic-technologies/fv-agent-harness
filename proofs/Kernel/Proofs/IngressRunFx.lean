import Kernel.Proofs.IngressRunSwitch
import Kernel.Proofs.ScheduleRunFxKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions FxState
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z a : PlatformState} {k : Nat} {I : Invariant}
  {t u : BusCpu} {o : StepObs} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem fxPublic {p : Addr} (h : Save.region i p) : ¬ Excluded p :=
  support_public _ (.workspace (Save.region_workspace i h))

omit [Kernel.Proofs.NetworkConfig] in
theorem savePublic (cpu : @Schedule.Input (bindAt e a) (input e a))
    (pc : a.cpu.RIP = 0x2074b0) (src : a.cpu.GPR[7] = slot i)
    (env : Save.Canonical (bindAt e a) Uart.Bus) :
    PublicIssue e a (saveResult (input e a) i) := by
  intro m status agree
  letI : Bindings := bindAt e a
  let s := input e a
  have frame : Frame Support a.cpu.external m := fun p hp => agree p (support_public p hp)
  have alt := SlotModel.CpuInput.alternate cpu ⟨m,status,[],[]⟩ frame
  refine ⟨saveResult (UserInstr.swap s status m) i,save_step alt pc i src env,?_⟩
  rw [save_swap]
  have kept : Frame (fun p => ¬ Excluded p) s.external.ram m := agree
  refine ⟨⟨rfl,rfl,?_⟩,?_,rfl⟩
  · exact fun p hp => (saveRam_pair s i kept p hp).symm
  · exact fun p hp => saveRam_keep s i m p (fun hit => fxPublic hit hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem restorePublic (cpu : @Schedule.Input (bindAt e a) (input e a))
    (pc : a.cpu.RIP = 0x2074c0) (src : a.cpu.GPR[7] = slot i)
    (image : ValidSlot a.cpu.external i) :
    PublicIssue e a (slotResult (input e a) i) := by
  intro m status agree
  letI : Bindings := bindAt e a
  let s := input e a
  have frame : Frame Support a.cpu.external m := fun p hp => agree p (support_public p hp)
  have alt := SlotModel.CpuInput.alternate cpu ⟨m,status,[],[]⟩ frame
  have mem : Frame Workspace s.external.ram m := frame.mono fun _ hp => .workspace hp
  have valid := image.frame (mem.mono fun _ => Save.region_workspace i)
  refine ⟨slotResult (UserInstr.swap s status m) i,(restore_slot alt pc i src valid).1,?_⟩
  rw [restore_swap _ _ _ _ mem]
  exact ⟨⟨rfl,rfl,fun p hp => (agree p hp).symm⟩,fun _ _ => rfl,rfl⟩

theorem Context.fxIssuedEffects {v : BusCpu}
    (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (ready : SlotModel.Ready w e (raiseSignal (sig k) x))
    (issued : FxState.Issued e (raiseSignal (sig k) x) v)
    (replay : PublicIssue e (raiseSignal (sig k) x) v)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u :=
  ctx.publicEffects pre issued.uniform.1 replay
    ((congrArg (fun q => q.Event_Blocked.NMI_BLOCKED) issued.fixed).trans ready.free)
    (issued.frame.mono fun p hp hit => support_public p (SlotModel.Support.workspace hit) hp)
    left right

theorem Context.saveEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : Schedule.SaveCheck w e sig i k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases step with kernel | ⟨ready,clear,pc,arg,_⟩
  · exact ctx.splitFilter left right fun normal => RunNmi.kernelEffects kernel ctx normal pre left right
  let a := raiseSignal (sig k) x
  letI : Bindings := bindAt e a
  have h := ready.raise (sig k)
  have cpu := h.cpuInput clear
  have env := Save.canonical ctx.left.initial.2.1 a
  have ip : a.cpu.RIP = 0x2074b0 := (congrArg View.pc (view_raise (sig k) x)).trans pc
  have regs : a.cpu.GPR = x.cpu.GPR := congrArg View.regs (view_raise (sig k) x)
  have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
  exact ctx.fxIssuedEffects pre h (save_issued cpu ip i src env)
    (savePublic cpu ip src env) left right

theorem Context.restoreEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (ready : SlotModel.Ready w e x)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) x))
    (pc : x.cpu.RIP = 0x2074c0) (arg : x.cpu.GPR[7] = slot i)
    (image : ValidSlot x.cpu.external i)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  let a := raiseSignal (sig k) x
  letI : Bindings := bindAt e a
  have h := ready.raise (sig k)
  have cpu := h.cpuInput clear
  have ip : a.cpu.RIP = 0x2074c0 := (congrArg View.pc (view_raise (sig k) x)).trans pc
  have regs : a.cpu.GPR = x.cpu.GPR := congrArg View.regs (view_raise (sig k) x)
  have src : a.cpu.GPR[7] = slot i := by rw [regs,arg]
  have valid : ValidSlot a.cpu.external i := (raised_fields (sig k) x).2.2.2.2.1.symm ▸ image
  exact ctx.fxIssuedEffects pre h (restore_issued cpu ip i src valid)
    (restorePublic cpu ip src valid) left right

end Kernel.Proofs.Direct.RunIngress
