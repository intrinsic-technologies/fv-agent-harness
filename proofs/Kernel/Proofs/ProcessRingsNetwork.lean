import Kernel.Proofs.ProcessRingsStep
import Kernel.Proofs.NetRunTestLive
import Kernel.Proofs.HighCertKernel

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {o : StepObs} {k : Nat} {pc : Addr} {op : Form}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {q : Addr}

theorem rowFiles (hp : BootRows q) : Registry.fileBytes q := by
  have := hp.bounds
  exact .inr ⟨by omega,by omega⟩

theorem rowInput (hp : BootRows q) : Direct.Inputs q :=
  Registry.PC.Journal.kept_input (.inr (rowFiles hp))

variable [Kernel.Proofs.NetworkConfig]

theorem NoRowChange.pause (hw : valid w) (s : KernelInterruption w e sig k a c o) :
    NoRowChange a c :=
  .kernel (.inl s) (s.stable.mono fun _ hp => Inputs.stable hw (rowInput hp)) (.inl s)

theorem NoRowChange.sample (hw : valid w) (s : SlotModel.NetRun.Sampled w e sig pc op k a c o) :
    NoRowChange a c := by
  refine .issue s.ready.toReady s.clear
    (s.frame.mono fun _ hp => Inputs.stable hw (rowInput hp)) ?_
  intro p v mem
  rw [s.stores] at mem
  contradiction

theorem NoRowChange.high (step : HighCert.KernelTrace D J w e sig k a c o)
    (fr : Frame BootRows a.cpu.external c.cpu.external)
    (src : KernelInterruption w e sig k a c o ∨ StoresAvoid BootRows e sig k a) :
    NoRowChange a c := by
  have pause (s : KernelInterruption w e sig k a c o) : NoRowChange a c :=
    .kernel (.inl s) fr (.inl s)
  rcases src with irq | stores
  · exact pause irq
  cases step with
  | pause irq => exact pause irq.slot
  | issue wit => exact .issue wit.ready.toReady wit.clear fr stores

end Kernel.Proofs.Direct.SlotModel.SysTransition
