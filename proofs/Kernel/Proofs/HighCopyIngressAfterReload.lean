import Kernel.Proofs.AssemblyPairedBar
import Kernel.Proofs.HighCopyIngressAfterMore
import Kernel.Proofs.UserFaultCleanupEvent
import Kernel.Proofs.ScheduleRunSwitchPlan
import Kernel.Proofs.IngressRunReturn
import Kernel.Proofs.UserCopyRunPairTrace
import Kernel.Proofs.IngressRunAttempt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly Assembly.Slice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ReloadSource (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x _ _ => ∃ s : Fin 16, SlotModel.Ready w e x ∧
    ¬ Resume.Pending (raiseSignal (sig k) x) ∧ x.cpu.RIP = 0x2074ec ∧
    x.cpu.GPR[7] = c6iMetalLayout.slotPml4 s ∧ x.cpu.CR3 = c6iMetalLayout.slotPml4 s

def UserLeave (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j x z r => ∃ (i : Fin 16) (k : Nat) (a : PlatformState) (o : StepObs),
    j = k+1 ∧ RunNmi.UserRoundTrip i w e sig k a x z o r

def PairedAll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x c o =>
  PairedAny w e sig b k x c o ∨ ReloadSource w e sig k x c o ∨
    (∃ D L, SlotModel.HighCert.TrapSecure D L w e sig k x c o ∧ CopyRead w e sig b k D) ∨
    (∃ i f, SlotModel.SysTransition.TrapExitStep w e sig i f k x c o) ∨
    UserLeave w e sig k x c o ∨
    ∃ next off src, NicBar.SlotRetirement w e sig next off src k x c o

variable {poll : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y c : PlatformState} {k : Nat} {o : StepObs} {t u : BusCpu} {I : Invariant}

theorem ReloadSource.effects (h : ReloadSource w e sig k x c o)
    (ctx : Context I FilterControl w e rx sig b k x y) (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  obtain ⟨s,ready,clear,pc,arg,root⟩ := h
  obtain ⟨_,_,_,act,_⟩ := Schedule.switch_action (i := some s) ready clear pc arg
    (UserMap.reload_installed ready root)
  exact ctx.trapSwitchEffects pre (Or.inr act) left right

theorem PairedAll.effects (h : PairedAll w e sig b k x c o)
    (ctx : Context I FilterControl w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u :=
  by
  rcases h with s | s | ⟨_,_,trace,sel⟩ | ⟨_,_,s⟩ | ⟨_,_,_,_,rfl,trip⟩ | ⟨_,_,_,ret⟩
  · exact s.effects ctx normal pre left right
  · exact s.effects ctx pre left right
  · exact ctx.copyTrapSecure normal pre trace (Copy.Agree.live ctx.pair sel) left right
  · exact ctx.trapExitEffects pre s left right
  · exact ctx.userLeaveEffects pre trip left right
  · exact ctx.slotBarEffects pre ret left right

theorem PairedAll.any (h : PairedAny w e sig b k x c o) : PairedAll w e sig b k x c o := Or.inl h

theorem PairedAll.reload {s : Fin 16} (ready : SlotModel.Ready w e x)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) x)) (pc : x.cpu.RIP = 0x2074ec)
    (arg : x.cpu.GPR[7] = c6iMetalLayout.slotPml4 s) (root : x.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    PairedAll w e sig b k x c o := Or.inr (Or.inl ⟨s,ready,clear,pc,arg,root⟩)

theorem PairedAll.cleanup (h : SlotModel.FaultDispatch.CleanupStep w e sig k x c o)
    (write : UserMap.ReloadWrite w e sig k x c o → ReloadSource w e sig k x c o) :
    PairedAll w e sig b k x c o := by
  rcases h with ((kc | tr | wr) | sw)
  · exact Or.inl (Or.inl (Or.inl kc))
  · exact Or.inl (Or.inl (Or.inr (Or.inl tr)))
  · exact Or.inr (Or.inl (write wr))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨none,sw⟩))))))))

theorem PairedAll.trapCopy {D : Addr → Prop} {L : Addr → UInt8 → Prop}
    (trace : SlotModel.HighCert.TrapSecure D L w e sig k x c o) (sel : CopyRead w e sig b k D) :
    PairedAll w e sig b k x c o := Or.inr (Or.inr (Or.inl ⟨D,L,trace,sel⟩))

theorem PairedAll.trapExit {i : Fin 16} {f : Addr}
    (step : SlotModel.SysTransition.TrapExitStep w e sig i f k x c o) :
    PairedAll w e sig b k x c o := Or.inr (Or.inr (Or.inr (Or.inl ⟨i,f,step⟩)))

theorem PairedAll.leave {i : Fin 16} {j : Nat} {a : PlatformState} {o' : StepObs}
    (trip : RunNmi.UserRoundTrip i w e sig j a x c o' o) :
    PairedAll w e sig b (j+1) x c o := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,a,o',rfl,trip⟩))))

theorem PairedAll.bar {next : Addr} {off : Nat} {src : BitVec 3}
    (ret : NicBar.SlotRetirement w e sig next off src k x c o) :
    PairedAll w e sig b k x c o :=
  .inr (.inr (.inr (.inr (.inr ⟨next,off,src,ret⟩))))

end Kernel.Proofs.Direct.RunIngress
