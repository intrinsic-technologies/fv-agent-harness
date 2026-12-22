import Kernel.Proofs.FsRunRecords

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {I : Invariant}
  {b c d z : PlatformState} {k : Nat} {i : Fin 16} {t : BusCpu} {o r : StepObs}

theorem Records.device {p : Addr} (h : Records p) (hw : valid w) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  unfold Records at h
  omega

theorem Records.stable {p : Addr} (h : Records p) (hw : valid w) : Resume.StableByte w p := by
  refine ⟨?_,fun hit => h.device hw (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩
  intro hit
  have lo : 0x1208fd8 ≤ p.toNat := hit.1
  unfold Records at h
  omega

end Kernel.Proofs.Direct.FsRun
