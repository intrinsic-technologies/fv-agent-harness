import Kernel.Proofs.ScheduleRunFxCall
import Kernel.Proofs.SlotModelKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {o : StepObs} {x : View} {ret : Addr}

theorem ret_mxcsr (edge : Edge e sig k b c o) (r : SlotModel.Retirement w e sig k b c o Form.ret) :
    c.cpu.MXCSR = b.cpu.MXCSR := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have ra := r.before.raise (sig k)
  have pc : a.cpu.RIP = b.cpu.RIP := congrArg View.pc (view_raise (sig k) b)
  have viewEq : project (input e a) = view b := view_raise (sig k) b
  have guard : Form.ret.guard (project (input e a)) := viewEq.symm ▸ r.guard
  have bytes : Encoded (input e a).RIP Form.ret.bytes := pc.symm ▸ r.site.bytes
  obtain ⟨_,u,step,book,_⟩ := r.site.checked a.tsc rfl (input e a) (ra.cpuInput r.clear)
    ra.vmx bytes guard
  have bus : BusStep e a u := step
  have first : c.cpu.MXCSR = u.MXCSR := congrArg (·.MXCSR) (SlotModel.stepCpu edge bus)
  have second : u.MXCSR = a.cpu.MXCSR := congrArg (·.MXCSR) book
  refine first.trans (second.trans ?_)
  unfold a
  rcases sig k with _ | (_ | _) <;> rfl

end Kernel.Proofs.Direct.Schedule
