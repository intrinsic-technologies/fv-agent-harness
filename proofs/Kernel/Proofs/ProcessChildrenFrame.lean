import Kernel.Proofs.ProcessFilesMarked
import Kernel.Proofs.FsRunFrame

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView
open FsRecovery (entry_number descriptor_reads)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {m n : Ram} {s : TraceStates} {k : Nat}

theorem Copyable.initial (top : Transport.initialTopology link s k) :
    Copyable (s k).cpu.external := by
  intro p d o slot kind
  rw [entry_number, (FsRun.boot_fd top p d).1] at slot
  have roles := FsRun.endpoint_cases (i := p) (fd := d) slot (Nat.succ_ne_zero _)
  have small : o.val < 8 := by
    rcases roles with ⟨_,h|h⟩|⟨_,h|h⟩|⟨_,h|h|h|h⟩ <;> omega
  have tag : ramReadU32 (s k).cpu.external (Transport.openFileAddr link o.val + 4) =
      (3 + o.val % 2).toUInt32 := (top.2.2.2.2.2 ⟨o.val,small⟩).2.1
  rw [tag] at kind
  rcases (show o.val % 2 = 0 ∨ o.val % 2 = 1 by omega) with even | odd
  · rw [even] at kind
    exact absurd kind (by decide)
  · rw [odd] at kind
    exact absurd kind (by decide)

theorem Copyable.frame (h : Copyable m) (same : FsRun.SameChannels m n) : Copyable n := by
  intro p d o slot kind
  have eq : FsRecovery.entry n p d = FsRecovery.entry m p d := by
    unfold FsRecovery.entry
    rw [(descriptor_reads _ _ _).2,(descriptor_reads _ _ _).2, same.fd]
  rw [eq] at slot ⊢
  exact h p d o slot (by rw [same.kind o]; exact kind)

end Kernel.Proofs.Direct.ProcessFiles
