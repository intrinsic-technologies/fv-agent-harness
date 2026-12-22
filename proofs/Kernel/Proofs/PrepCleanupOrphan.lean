import Kernel.Proofs.PrepCleanupPlan
import Kernel.Proofs.PrepCleanupUnmap
import Kernel.Proofs.FsSyscallNoAlloc

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserMap (cr3Addr)
open Assembly.Slice (CheckedTick)
open Registry.PC.Journal (kept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Kept w e sig k a c o ∧ Frame kept a.cpu.external c.cpu.external ∧
    RunMac.BeforeStore e (raiseSignal (sig k) a)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {model a b c : PlatformState} {o : StepObs} {i : Fin 16} {sp ret : Addr}

theorem Tick.kept (h : Tick w e sig k a c o) : Kept w e sig k a c o := h.1

theorem Tick.frame (h : Tick w e sig k a c o) : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external := h.2.1

theorem Tick.files (h : Tick w e sig k a c o) :
    Frame Registry.fileBytes a.cpu.external c.cpu.external :=
  h.2.1.mono fun _ hp => .inr hp

theorem Tick.beforeStore (h : Tick w e sig k a c o) : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
  h.2.2

theorem CleanTick.tick (h : CleanTick w e sig model k a c o) : Tick w e sig k a c o :=
  ⟨⟨h.1.1,FsRecovery.Close.NoAllocation.ofFile (h.2.1.mono fun _ hp => .inr hp),h.2.2.2⟩,
    h.2.1,h.2.2.1⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
