import Kernel.Proofs.HighCopyIngressAfterStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly Assembly.Slice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def PairedMore (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x c o =>
  (∃ i, Schedule.SaveCheck w e sig i k x c o) ∨
  Schedule.StartDetail w e sig k x c o ∨
  (∃ i, Schedule.ChangeDetail w e sig i k x c o) ∨
  SlotModel.Schedule.FreshStep w e sig k x c o ∨
  (∃ ip sp fl, Schedule.UserReturn.AtIret w e (raiseSignal (sig k) x) ip sp fl) ∨
  (∃ i f, SlotModel.ReturnStep w e sig i f k x c o) ∨
  SlotModel.SysTransition.DispatchStep w e sig k x c o ∨
  (∃ i, Schedule.TrapSwitchCheck w e sig i k x c o)

def PairedAny (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x c o =>
  PairedStep w e sig b k x c o ∨ PairedMore w e sig k x c o

variable {poll : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y c : PlatformState} {k : Nat} {o : StepObs} {t u : BusCpu} {I : Invariant}

theorem PairedMore.effects (h : PairedMore w e sig k x c o)
    (ctx : Context I FilterControl w e rx sig b k x y) (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases h with ⟨_,s⟩ | s | ⟨_,s⟩ | s | ⟨_,_,_,s⟩ | ⟨_,_,s⟩ | s | ⟨_,s⟩
  · exact ctx.saveEffects pre s left right
  · exact ctx.startEffects pre s left right
  · exact ctx.changeEffects pre s left right
  · exact ctx.freshEffects pre s left right
  · exact ctx.iretEffects pre s left right
  · exact ctx.returnEffects pre s left right
  · exact ctx.dispatchEffects pre s left right
  · exact ctx.trapSwitchEffects pre s left right

theorem PairedAny.effects (h : PairedAny w e sig b k x c o)
    (ctx : Context I FilterControl w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u :=
  h.elim (fun s => s.effects ctx normal pre left right)
    (fun s => s.effects ctx pre left right)

theorem PairedAny.kernel (h : SlotModel.KernelChecked w e sig k x c o) :
    PairedAny w e sig b k x c o := Or.inl (Or.inl h)

theorem PairedAny.pid (h : SlotModel.SysTransition.PidStep w e sig k x c o) :
    PairedAny w e sig b k x c o := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.dispatch)))))))

theorem PairedAny.visit {i : Fin 16} (h : SlotModel.Schedule.VisitStep w e sig i k x c o) :
    PairedAny w e sig b k x c o :=
  h.elim (fun s => Or.inr (Or.inr (Or.inr (Or.inl ⟨i,s⟩))))
    (fun s => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl s)))))

theorem PairedAny.exit {i : Fin 16} {f : Addr} (h : SlotModel.ExitStep w e sig i f k x c o) :
    PairedAny w e sig b k x c o :=
  h.elim (fun s => Or.inl (Or.inl s))
    (fun s => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,f,s⟩)))))))

end Kernel.Proofs.Direct.RunIngress
