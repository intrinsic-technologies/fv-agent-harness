import Kernel.Proofs.HighCertBook
import Kernel.Proofs.ProcessSwitchFrame
import Kernel.Proofs.ProcessSwitchScalar

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c : PlatformState} {o : StepObs} {x : View} {pc : Addr} {op : Form}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
private theorem bookFields {signal : Option AsyncSignal}
    (book : residue c.cpu = op.book (eraseBus (input e (raiseSignal signal b)))) :
    VectorFpRegsEq c.cpu b.cpu := by
  have fields := op.fp (eraseBus (input e (raiseSignal signal b))) b.cpu.external
  rw [← book] at fields
  rcases signal with _ | (_ | _) <;> exact fields

namespace SlotModel

theorem Retirement.vectorFp (ret : Retirement w e sig i b c o op) :
    VectorFpRegsEq c.cpu b.cpu :=
  bookFields (op := op) (e := e) (signal := sig i) ret.book

theorem Trap.Retirement.vectorFp (ret : Trap.Retirement w e sig i b c o op) :
    VectorFpRegsEq c.cpu b.cpu :=
  bookFields (op := op) (e := e) (signal := sig i) ret.book

theorem HighCert.TrapWitness.vectorFp (h : HighCert.TrapWitness D J w e sig i b c o x pc op) :
    VectorFpRegsEq c.cpu b.cpu :=
  bookFields (op := op) (e := e) (signal := sig i) h.book

theorem HighCert.Witness.vectorFp (h : HighCert.Witness D J w e sig i b c o x pc op) :
    VectorFpRegsEq c.cpu b.cpu :=
  h.trapWitness.vectorFp

end SlotModel

omit [Kernel.Proofs.NetworkConfig] in
theorem ProcessSwitch.Simd.ofVectorFp (eq : VectorFpRegsEq c.cpu b.cpu) :
    ProcessSwitch.Simd b c :=
  ⟨(ProcessSwitch.floatingPoint eq).xmm,(ProcessSwitch.floatingPoint eq).mxcsr⟩

end Kernel.Proofs.Direct
