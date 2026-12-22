import Kernel.Proofs.ProcessSwitchPauseFp
import Kernel.Proofs.ScheduleRunStartupDetail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {o : StepObs} {gs : Bool} {v : Addr}
  {d : DataReg} {i : Fin 16} {dest : Option (Fin 16)}

theorem Control.baseVectorFp (h : Control w e sig k b c o) (loc : BaseAt b gs v)
    (edge : Edge e sig k b c o) : VectorFpRegsEq c.cpu b.cpu := by
  let z := raiseSignal (sig k) b
  letI : Bindings := bindAt e z
  have hz := h.ready.raise (sig k)
  have rz : Matches (view b) (view z) := by
    unfold z
    rw [view_raise]
    exact .refl _
  have step := ((loc.transfer rz).uniform (hz.cpuInput h.clear) hz.vmx).1
  rw [SlotModel.stepCpu edge step]
  cases gs <;> exact SlotModel.raiseVectorFp (sig k) b

theorem Control.nullVectorFp (h : Control w e sig k b c o) (loc : NullAt b d)
    (edge : Edge e sig k b c o) : VectorFpRegsEq c.cpu b.cpu := by
  let z := raiseSignal (sig k) b
  letI : Bindings := bindAt e z
  have hz := h.ready.raise (sig k)
  have regs : z.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have atZ : NullAt z d := ⟨(congrArg View.pc (view_raise (sig k) b)).trans loc.pc,
    by rw [regs,loc.ax],(SlotModel.DataKept.raise b (sig k)).segments loc.seg⟩
  rw [SlotModel.stepCpu edge (atZ.uniform (hz.cpuInput h.clear)).1]
  cases d <;> exact SlotModel.raiseVectorFp (sig k) b

theorem switchVectorFp (h : SlotModel.Ready w e b) (clear : ¬Resume.Pending (raiseSignal (sig k) b))
    (pc : b.cpu.RIP = 0x2074ec) (src : b.cpu.GPR[7] = root dest)
    (target : Installed b.cpu.external dest) (edge : Edge e sig k b c o) :
    VectorFpRegsEq c.cpu b.cpu := by
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  have ha := h.raise (sig k)
  have reg : a.cpu.GPR = b.cpu.GPR := congrArg View.regs (view_raise (sig k) b)
  have mem : a.cpu.external = b.cpu.external := (raised_fields (sig k) b).2.2.2.2.1
  have installed : Installed a.cpu.external dest := mem.symm ▸ target
  have loc : a.cpu.RIP = 0x2074ec := (congrArg View.pc (view_raise (sig k) b)).trans pc
  have arg : a.cpu.GPR[7] = root dest := by rw [reg,src]
  have step := (switch_uniform (ha.cpuInput clear) loc ha.vmx arg installed).1
  rw [SlotModel.stepCpu edge step]
  exact SlotModel.raiseVectorFp (sig k) b

theorem Switched.vectorFp (h : Switched w e sig k b c o dest) (edge : Edge e sig k b c o) :
    VectorFpRegsEq c.cpu b.cpu :=
  switchVectorFp h.control.ready h.control.clear h.pc h.src h.target edge

end Kernel.Proofs.Direct.Schedule
