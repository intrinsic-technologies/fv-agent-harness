import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.SlotModelTrapPause

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {op : Form}
variable {len : Nat} {use : Use} {f : Addr → Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem record_mxcsr (len : Nat) (use : Use) (f : Addr → Bool) (s : X86.State Unit) :
    (record len use f s).MXCSR = s.MXCSR := by
  cases use <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem raised_mxcsr (b : PlatformState) (signal : Option AsyncSignal) :
    (raiseSignal signal b).cpu.MXCSR = b.cpu.MXCSR := by
  rcases signal with _ | (_ | _) <;> rfl

theorem Retirement.book (ret : Retirement w e sig i b c o op) :
    residue c.cpu = op.book (eraseBus (input e (raiseSignal (sig i) b))) := by
  let a := raiseSignal (sig i) b
  letI : Bindings := bindAt e a
  have h := ret.before.raise (sig i)
  have ip : a.cpu.RIP = b.cpu.RIP := congrArg View.pc (view_raise (sig i) b)
  have g : op.guard (view a) := (view_raise (sig i) b).symm ▸ ret.guard
  obtain ⟨_,v,step,bk,_⟩ := ret.site.checked a.tsc rfl (input e a) (h.cpuInput ret.clear)
    h.vmx (ip.symm ▸ ret.site.bytes) g
  obtain ⟨t,issued,svc⟩ := ret.bus
  have eq := RunSecurity.bus_unique issued.uniform.1 (show BusStep e a v from step)
  rw [svc.cpu,eq]
  exact bk

theorem Retirement.mxcsrOf (ret : Retirement w e sig i b c o op)
    (unchanged : ∀ s, (op.book s).MXCSR = s.MXCSR) : c.cpu.MXCSR = b.cpu.MXCSR :=
  Eq.trans (congrArg (·.MXCSR) ret.book)
    ((unchanged (eraseBus (input e (raiseSignal (sig i) b)))).trans (raised_mxcsr b (sig i)))

theorem Trap.Retirement.book (ret : Trap.Retirement w e sig i b c o op) :
    residue c.cpu = op.book (eraseBus (input e (raiseSignal (sig i) b))) := by
  let a := raiseSignal (sig i) b
  letI : Bindings := bindAt e a
  have h := ret.before.raise (sig i)
  have back : UserRun.TrapBacked a.cpu.external := by
    rw [show a.cpu.external = b.cpu.external from (raised_fields (sig i) b).2.2.2.2.1]
    exact ret.back
  have cpu : Trap.CpuInput (input e a) :=
    ⟨(h.cpuInput ret.clear).armed,h.code.codeImage,.ofTrap h.present back⟩
  have ip : a.cpu.RIP = b.cpu.RIP := congrArg View.pc (view_raise (sig i) b)
  have g : op.guard (view a) := (view_raise (sig i) b).symm ▸ ret.guard
  obtain ⟨_,v,step,bk,_⟩ := ret.site.checked a.tsc rfl (input e a) cpu h.vmx
    (ip.symm ▸ ret.site.bytes) g
  obtain ⟨t,issued,svc⟩ := ret.bus
  have eq := RunSecurity.bus_unique issued.uniform.1 (show BusStep e a v from step)
  rw [svc.cpu,eq]
  exact bk

theorem Trap.Retirement.mxcsrOf (ret : Trap.Retirement w e sig i b c o op)
    (unchanged : ∀ s, (op.book s).MXCSR = s.MXCSR) : c.cpu.MXCSR = b.cpu.MXCSR :=
  Eq.trans (congrArg (·.MXCSR) ret.book)
    ((unchanged (eraseBus (input e (raiseSignal (sig i) b)))).trans (raised_mxcsr b (sig i)))

omit [Kernel.Proofs.NetworkConfig] in
theorem mxcsrEnter (edge : Edge e sig i b d o)
    (h : let a := raiseSignal (sig i) b
         RunNmi.Prepared (bindAt e a) (input e a)) :
    d.cpu.MXCSR = b.cpu.MXCSR :=
  Eq.trans (congrArg (·.MXCSR) (stepCpu edge (RunNmi.uniform_enter h).1))
    (raised_mxcsr b (sig i))

theorem KernelInterruption.mxcsr (h : KernelInterruption w e sig i b c o) :
    c.cpu.MXCSR = b.cpu.MXCSR := by
  cases h with
  | enter p => exact mxcsrEnter p.trip.enter p.prepared
  | @leave k a d c o r p =>
    exact Eq.trans (congrArg (·.MXCSR) p.returnCpu) (raised_mxcsr b (sig (k+1)))

theorem Trap.Interruption.mxcsr (h : Trap.Interruption w e sig i b c o) :
    c.cpu.MXCSR = b.cpu.MXCSR := by
  cases h with
  | enter p => exact mxcsrEnter p.trip.enter p.prepared
  | @leave z k a d c o r p =>
    rw [p.leave.cpu]
    cases z <;> exact raised_mxcsr b (sig (k+1))

end Kernel.Proofs.Direct.SlotModel
