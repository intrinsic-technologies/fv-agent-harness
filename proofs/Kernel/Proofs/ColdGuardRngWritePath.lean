import Kernel.Proofs.HighCopyWritePool
import Kernel.Proofs.HighCertPublic
import Kernel.Proofs.ColdGuardRngWriteLayout
import Kernel.Proofs.FsRunRecords

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {n k : Nat} {x : View} {Q R : View → Prop}

structure State (w : InitialWorld) (m : Ram) : Prop where
  boot : BootState w m
  layout : LayoutWord m
  pool : Direct.HighCopy.PoolBacked m
  present : Direct.Present m

variable {a b : Ram}

theorem State.frame (h : State w a) (fr : Frame Records a b)
    (keep : ∀ p, (peek a p).isSome → (peek b p).isSome) : State w b := by
  have metadata : Frame Metadata a b := by
    apply fr.mono
    rintro p (lo | hi)
    · unfold Window at lo
      unfold Records
      omega
    · unfold Records
      omega
  have secret : AgreeOn secretMetaRegions a b := by
    have bounds : ∀ r ∈ secretMetaRegions, 0x20d000 ≤ r.start ∧ r.start + r.size ≤ 0x629300 :=
      by decide +kernel
    intro r hr j hj
    have := bounds r hr
    symm
    apply fr
    unfold Records
    rw [addr_nat (by omega)]
    omega
  have key := SecretInv.of_agreeOn secret h.boot.key
  refine ⟨h.boot.after_files metadata key.no_fd, h.layout.frame (fr.mono ?_),
    Direct.HighCopy.PoolBacked.keep h.pool keep, fun p hp => keep p (h.present p hp)⟩
  intro p hp
  unfold Window at hp
  unfold Records
  omega

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
