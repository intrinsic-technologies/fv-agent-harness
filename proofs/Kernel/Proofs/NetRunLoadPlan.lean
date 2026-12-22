import Kernel.Proofs.NetRunLoadLive
import Kernel.Proofs.HighCertPauses

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NicAdmin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {o : StepObs} {i : Nat} {pc : Addr} {op : Form}

def LoadCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => HighCert.Interruption w e sig k a c o ∨ ∃ pc op, LoadWitness w e sig pc op k a c o

namespace LoadCheck
variable (h : LoadCheck w e sig i b c o)
include h

theorem preserves : RunService.Preserves e sig i b c o := by
  rcases h with irq | ⟨_,_,hit⟩
  · exact .interrupt irq.slot irq.replays
  · exact hit.preserves

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) := by
  rcases h with irq | ⟨_,_,hit⟩
  · exact irq.replays
  · exact hit.replays

theorem stores (p : Addr) (v : UInt8) (mem : (p,v) ∈ storesAt e (raiseSignal (sig i) b)) :
    NmiFrameBytes awsInterruptProfile p := by
  rcases h with irq | ⟨_,_,hit⟩
  · exact irq.stores p v mem
  · rw [hit.stores] at mem
    contradiction

end LoadCheck

structure LoadResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc : Addr) (op : Form) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  segments : Segments c
  kept : Kept b c
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  last : ∃ k a o, j = k+1 ∧ Span e sig (HighCert.Interruption w e sig) i b k a ∧
    Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧
    LoadWitness w e sig pc op k a c o

end Kernel.Proofs.Direct.SlotModel.NicAdmin
