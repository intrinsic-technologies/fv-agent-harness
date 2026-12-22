import Kernel.Proofs.AssemblyExecMixed
import Kernel.Proofs.HighCopyPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

omit [Kernel.Proofs.NetworkConfig] in
theorem pool_stable (hw : valid w) {p : Addr} (hp : c6iMetalLayout.ramfsPool.contains p) :
    Resume.StableByte w p := by
  have b : 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 := hp
  refine ⟨?_,fun hit => Direct.HighCopy.PoolBacked.off_nic hw p hp
    (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩
  rw [InterruptFrame.inside]
  omega

theorem validatorPool {a c : PlatformState} {k l : Nat} {m : Ram} (hw : valid w)
    (pool : Direct.HighCopy.PoolBacked a.cpu.external)
    (path : Span e sig (HighCert.ExecTick w e sig) k a l c)
    (stable : Frame (Resume.StableByte w) m c.cpu.external)
    (mem : restricted w a.cpu.external) : Direct.HighCopy.PoolBacked m := by
  have sp := execSpan a hw mem path
  intro p hp
  change (peek m p).isSome = true
  rw [← stable p (pool_stable hw hp)]
  exact sp.backing p (pool p hp)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
