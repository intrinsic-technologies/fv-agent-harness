import Kernel.Proofs.ScheduleRunIretPost
import Kernel.Proofs.SysTransitionNullLive
import Kernel.Proofs.SlotModelKernel

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SysTransition (ReturnAt returnFlags sanitize)
open Schedule.UserReturn (AtIret)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {x y : PlatformState} {o : StepObs} {i : Fin 16} {ip sp f : Addr}

private theorem raisedFp (s : Option AsyncSignal) (x : PlatformState) :
    VectorFpRegsEq (raiseSignal s x).cpu x.cpu := by
  rcases s with _ | (_ | _) <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

theorem sysretEdge (edge : Edge e sig k x y o)
    (site : ReturnAt w e (raiseSignal (sig k) x) i f ∨
      SysTransition.FromTrap.At w e (raiseSignal (sig k) x) i f) :
    y.cpu.CS.selector = 0x2b ∧ y.cpu.SS.selector = 0x23 ∧
    y.cpu.RFLAGS = returnFlags (sanitize f) ∧
    SlotModel.DataKept x y ∧ VectorFpRegsEq y.cpu x.cpu := by
  have bus : BusStep e (raiseSignal (sig k) x) (SysTransition.leave (input e (raiseSignal (sig k) x))) :=
    site.elim (fun h => h.bus) (fun h => h.bus)
  have r11 : (raiseSignal (sig k) x).cpu.GPR[11] = sanitize f :=
    site.elim (fun h => h.flags) (fun h => h.flags)
  have cpu := SlotModel.stepCpu edge bus
  have data : SlotModel.DataKept (raiseSignal (sig k) x) y := by
    constructor <;> rw [cpu] <;> rfl
  refine ⟨?_,?_,?_,(SlotModel.DataKept.raise x (sig k)).trans data,?_⟩
  · rw [cpu]; rfl
  · rw [cpu]; rfl
  · rw [cpu]
    exact SysTransition.leave_flags (s := input e (raiseSignal (sig k) x)) r11
  rw [cpu]
  exact raisedFp (sig k) x

theorem iretEdge (edge : Edge e sig k x y o)
    (site : AtIret w e (raiseSignal (sig k) x) ip sp f) :
    y.cpu.CS.selector = 0x2b ∧ y.cpu.SS.selector = 0x23 ∧
    y.cpu.RFLAGS = RunNmi.iretFlags x.cpu.RFLAGS f ∧
    y.cpu.DS = RunNmi.filtered x.cpu.DS ∧ y.cpu.ES = RunNmi.filtered x.cpu.ES ∧
    y.cpu.FS = RunNmi.based x.cpu.FS ∧ y.cpu.GS = RunNmi.based x.cpu.GS ∧
    Get_Segment_Base y.cpu.FS = Get_Segment_Base x.cpu.FS ∧
    Get_Segment_Base y.cpu.GS = Get_Segment_Base x.cpu.GS ∧
    VectorFpRegsEq y.cpu x.cpu := by
  have keep := SlotModel.DataKept.raise x (sig k)
  have data := site.ret.data
  have flags : (raiseSignal (sig k) x).cpu.RFLAGS = x.cpu.RFLAGS :=
    congrArg View.flags (view_raise (sig k) x)
  rw [SlotModel.stepCpu edge site.bus]
  exact ⟨rfl,rfl,congrArg (fun v => RunNmi.iretFlags v f) flags,
    congrArg RunNmi.filtered keep.ds,congrArg RunNmi.filtered keep.es,
    congrArg RunNmi.based keep.fs,congrArg RunNmi.based keep.gs,
    (RunNmi.base_eq data.fs data.fsBase).trans (congrArg Get_Segment_Base keep.fs),
    (RunNmi.base_eq data.gs data.gsBase).trans (congrArg Get_Segment_Base keep.gs),
    raisedFp (sig k) x⟩

end Kernel.Proofs.Direct.ProcessSwitch
