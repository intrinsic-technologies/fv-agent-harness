import Kernel.Proofs.ProcessSwitchReturn
import Kernel.Proofs.UserFaultSurvivorRestoreReturns
import Kernel.Proofs.RunNmiFetch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SysTransition (ReturnAt returnFlags)
open Schedule.UserReturn (AtIret)
open SlotModel.FaultDispatch (SavedStep)
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {o r : StepObs} {i : Fin 16} {ip sp f : Addr}

def FetchClear (x : PlatformState) : Prop :=
  x.cpu.Event_Blocked.MOVSS_BLOCKING = false ∧
  x.cpu.Debug_Single_Step_Trap_Detected = false ∧
  x.cpu.Repeat_String_Operation = false

theorem bootClear {online : Bool} (out : Registry.Returned w e sig b online ip sp f k y) :
    FetchClear y := by
  obtain ⟨_,_,_,_,site,rfl⟩ := out.issue
  exact ⟨site.ready.run.movss,site.ready.run.singleStep,site.ready.run.repeatClear⟩

theorem iretClear (edge : Edge e sig k x y o)
    (site : AtIret w e (raiseSignal (sig k) x) ip sp f) : FetchClear y := by
  have run := site.ready.run
  unfold FetchClear
  rw [SlotModel.stepCpu edge site.bus]
  exact ⟨run.movss,run.singleStep,run.repeatClear⟩

theorem sysretClear (edge : Edge e sig k x y o)
    (site : ReturnAt w e (raiseSignal (sig k) x) i f ∨
      SysTransition.FromTrap.At w e (raiseSignal (sig k) x) i f) : FetchClear y := by
  letI : Bindings := bindAt e (raiseSignal (sig k) x)
  have cpu := site.elim (fun s => s.cpu) (fun s => s.cpu)
  have bus : BusStep e (raiseSignal (sig k) x) (SysTransition.leave (input e (raiseSignal (sig k) x))) :=
    site.elim (fun s => s.bus) (fun s => s.bus)
  have run := cpu.armed.ready
  unfold FetchClear
  rw [SlotModel.stepCpu edge bus]
  exact ⟨run.movss,run.singleStep,run.repeatClear⟩

theorem savedClear (path : Span e sig (SavedStep w e sig i f) k x l y)
    (src : x.cpu.CPL = 0) (user : y.cpu.CPL = 3) : FetchClear y := by
  have impossible {c : PlatformState} (zero : c.cpu.CPL = 0) (three : c.cpu.CPL = 3) :
      FetchClear c := absurd (zero.symm.trans three) (by decide)
  cases path with
  | zero => exact impossible src user
  | snoc _ edge step =>
    rcases step with rich | last | ordinary
    · exact impossible rich.1.1.1.priv.2 user
    · cases last.step with
      | pause pause => exact impossible (SlotModel.Trap.Checked.priv (.inl pause)).2 user
      | sysret _ site => exact sysretClear (i := i) (f := f) edge (.inr site)
    rcases ordinary.1.1 with kernel | last
    · exact impossible kernel.priv.2 user
    cases last with
    | pause pause => exact impossible pause.priv.2 user
    | sysret _ site => exact sysretClear (i := i) (f := f) edge (.inl site)

theorem nmiClear (trip : RunNmi.UserRoundTrip i w e sig k x z y o r)
    (ordinary : x.cpu.Repeat_String_Operation = false ∧
      x.cpu.Event_Blocked.MOVSS_BLOCKING = false) :
    FetchClear y ∧ y.cpu.RFLAGS = x.cpu.RFLAGS := by
  refine ⟨?_,by rw [trip.flags,expectedNmiSavedRflags,ordinary.1]; rfl⟩
  letI : Bindings := bindAt e (raiseSignal (sig (k+1)) z)
  have run := trip.returning.armed.ready
  unfold FetchClear
  rw [trip.leave.cpu]
  exact ⟨run.movss,run.singleStep,run.repeatClear⟩

end Kernel.Proofs.Direct.ProcessSwitch
