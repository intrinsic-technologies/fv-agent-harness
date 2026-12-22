import Kernel.Proofs.FsRunFrame
import Kernel.Spec.Guarantees.ProcessView.Files

namespace Kernel.Proofs.Direct.ServiceNoFile
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView
open FsRun (number fileKind)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

def Safe (m : Ram) : Prop :=
  ∀ p : Slot, p.val < 3 → p ≠ 1 → ∀ (d : Fin 32) (o : Files.Description),
    number m p d = o.val + 1 → ¬ (fileKind m (o.val + 1) = 1 ∨ fileKind m (o.val + 1) = 2)

variable {m n : Ram} {s : TraceStates} {k : Nat}

theorem Safe.excludes {x : PlatformState} (h : Safe x.cpu.external)
    (p : Slot) (small : p.val < 3) (other : p ≠ 1) (fd : Nat) (o : Files.Description)
    (u : Files.Inode) : ¬ Files.File x p fd o u := by
  rintro ⟨⟨d,_,idx,_⟩,kind,_⟩
  apply h p small other d o idx
  unfold fileKind
  rw [Nat.add_sub_cancel]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with eq | eq <;> rw [eq] <;> decide

theorem Safe.initial (top : Transport.initialTopology link s k) :
    Safe (s k).cpu.external := by
  intro p _ _ d o idx
  unfold number at idx
  rw [(FsRun.boot_fd top p d).1] at idx
  have roles := FsRun.endpoint_cases (i := p) (fd := d) idx (Nat.succ_ne_zero _)
  have small : o.val < 8 := by
    rcases roles with ⟨_,h|h⟩|⟨_,h|h⟩|⟨_,h|h|h|h⟩ <;> omega
  have tag : ramReadU32 (s k).cpu.external (Transport.openFileAddr link o.val + 4) =
      (3 + o.val % 2).toUInt32 := (top.2.2.2.2.2 ⟨o.val,small⟩).2.1
  unfold fileKind
  rw [Nat.add_sub_cancel,tag]
  rcases (show o.val % 2 = 0 ∨ o.val % 2 = 1 by omega) with eq | eq <;> rw [eq] <;> decide

theorem Safe.frame (h : Safe m) (same : FsRun.SameChannels m n) : Safe n := by
  intro p small other d o idx
  have old : number m p d = o.val + 1 := by
    unfold number at idx ⊢
    rw [FsRun.fd_low, same.fd, ← FsRun.fd_low]
    exact idx
  have kind := h p small other d o old
  unfold fileKind at kind ⊢
  rw [Nat.add_sub_cancel,same.kind o] at kind
  rw [Nat.add_sub_cancel]
  exact kind

theorem Safe.forkEntry {c : Slot} (h : Safe m) (big : 3 ≤ c.val)
    (others : ∀ (q : Slot) (fd : Fin 32), q ≠ c →
      ramReadU32 n (Transport.fdAddr link q fd) = ramReadU32 m (Transport.fdAddr link q fd))
    (files : ∀ r, r ≠ 0 → r ≤ 128 → fileKind n r = fileKind m r ∧
      FsRun.object n r = FsRun.object m r) : Safe n := by
  intro q small other d o idx
  have ne : q ≠ c := fun eq => Nat.ne_of_lt (Nat.lt_of_lt_of_le small big) (congrArg Fin.val eq)
  rw [(files (o.val + 1) (by omega) (by omega)).1]
  apply h q small other d o
  unfold number at idx ⊢
  rw [FsRun.fd_low,others q d ne,← FsRun.fd_low] at idx
  exact idx

end Kernel.Proofs.Direct.ServiceNoFile
