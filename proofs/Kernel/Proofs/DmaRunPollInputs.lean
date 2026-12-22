import Kernel.Proofs.DmaRunDoorView
import Kernel.Proofs.DmaRunInputs
import Kernel.Proofs.NicBarConfigBytes

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192

variable {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState}
  {k : Nat} {o : StepObs} {m : Ram}

theorem input_dma (p : Addr) (hp : InputByte p) : c6iMetalLayout.nicDma.contains p := by
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold InputByte at hp
  omega

def AcqCheck (e : PlatformEnv) (sig : SignalSchedule) : Check := fun i a _ obs =>
  obs.mmioWrites = [] ∧ ∃ r, retiredMemory e (raiseSignal (sig i) a) = some r ∧
    Frame (fun p => c6iMetalLayout.nicDma.contains p ∨ NicBar.ConfigBytes p) a.cpu.external r

theorem AcqCheck.events (chk : AcqCheck e sig k x y o) : ∀ u ∈ o.mmioWrites, DataDoor u := by
  rw [chk.1]
  intro u hit
  contradiction

theorem AcqCheck.cpu (chk : AcqCheck e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m) :
    Frame c6iMetalLayout.nicDma.contains x.cpu.external m ∧ Frame NicBar.ConfigBytes x.cpu.external m := by
  obtain ⟨_,r,eq,fr⟩ := chk
  rw [Option.some.inj (ret.symm.trans eq)]
  exact ⟨fr.mono fun _ hp => .inl hp,fr.mono fun _ hp => .inr hp⟩

end Kernel.Proofs.Direct.DmaRun
