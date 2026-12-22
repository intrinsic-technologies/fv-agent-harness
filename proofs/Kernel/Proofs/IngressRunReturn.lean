import Kernel.Proofs.IngressRunCuts
import Kernel.Proofs.SysTransitionTrapResume
import Kernel.Proofs.SysTransitionStart
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.IngressRunPublic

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
  {x y b z a : PlatformState} {k : Nat} {I : Invariant} {J : Strengthening}
  {t u : BusCpu} {o : StepObs} {i : Fin 16} {f : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem sysretPublic (cpu : @Schedule.Input (bindAt e a) (input e a))
    (ready : SysTransition.ReturnReady (input e a) ∨ SysTransition.FromTrap.Ready (input e a))
    (pc : a.cpu.RIP = 0x207159) :
    PublicIssue e a (SysTransition.leave (input e a)) := by
  intro m status agree
  letI : Bindings := bindAt e a
  let v : Uart.Bus := ⟨m,status,[],[]⟩
  have frame : Frame Support a.cpu.external m := fun p hp => agree p (support_public p hp)
  have code := cpu.code.frame (frame.mono fun _ hp => .inl hp)
  have tables := frame.mono (Q := BootPT.area) fun _ hp => .inr (.inl hp)
  refine ⟨{SysTransition.leave (input e a) with external := v},?_,
    ⟨rfl,rfl,fun p hp => (agree p hp).symm⟩,fun _ _ => rfl,rfl⟩
  rcases ready with kernel | trap
  · exact SysTransition.slot_replay cpu kernel pc v code tables
  · exact SysTransition.FromTrap.slotReplay cpu trap pc v code tables

theorem Context.sysretEffects (ctx : Context I (Stage (Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (bus : BusStep e (raiseSignal (sig k) x) (SysTransition.leave (input e (raiseSignal (sig k) x))))
    (replay : PublicIssue e (raiseSignal (sig k) x)
      (SysTransition.leave (input e (raiseSignal (sig k) x))))
    (free : (raiseSignal (sig k) x).cpu.Event_Blocked.NMI_BLOCKED = false)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  have eq := RunSecurity.bus_unique left bus
  subst t
  have frame : Frame Excluded x.cpu.external (raiseSignal (sig k) x).cpu.external := by
    rw [(raised_fields (sig k) x).2.2.2.2.1]
    exact .refl _
  exact ctx.twinAfter same left right (ctx.pair.twinOfReplay same frame right replay)
    (pre.frame frame) (.inl free)

theorem Context.returnEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : SlotModel.ReturnStep w e sig i f k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  apply ctx.splitFilter left right
  intro normal
  cases step with
  | pause pause => exact (RunNmi.slotInterruptLocal pause ctx normal pre).2 _ _ left right
  | sysret h q =>
    exact ctx.sysretEffects (normal.elim And.left And.left) pre q.bus
      (sysretPublic q.cpu (.inl q.ready) q.pc) (h.raise (sig k)).free left right

theorem Context.trapExitEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (step : SlotModel.SysTransition.TrapExitStep w e sig i f k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  apply ctx.splitFilter left right
  intro normal
  rcases step with trap | ret
  · exact RunNmi.trapEffects trap ctx normal pre left right
  cases ret with
  | pause pause => exact RunNmi.trapEffects (.inl pause) ctx normal pre left right
  | sysret h q =>
    exact ctx.sysretEffects (normal.elim And.left And.left) pre q.bus
      (sysretPublic q.cpu (.inr q.ready) q.pc) (h.raise (sig k)).free left right

theorem Context.dispatchEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (step : SlotModel.SysTransition.DispatchStep w e sig k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  apply ctx.splitFilter left right
  intro normal
  rcases step with db | kernel
  · exact db.effects ctx normal pre left right
  · exact RunNmi.kernelEffects kernel ctx normal pre left right

end Kernel.Proofs.Direct.RunIngress
