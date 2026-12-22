import Kernel.Proofs.ProcessFileBytesRows
import Kernel.Proofs.ProcessFileBytesFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {s : TraceStates} {i j k t pos : Nat} {u : Files.Inode}

omit [Kernel.Proofs.NetworkConfig] in
theorem Stable.trans (left : Stable s i k u pos) (right : Stable s k j u pos)
    (bound : k ≤ j) : Stable s i j u pos := by
  intro l lo hi
  rcases Nat.le_total k l with late | early
  · exact right l late hi
  obtain ⟨a,b,c⟩ := left l lo early
  obtain ⟨d,_,e⟩ := right k (Nat.le_refl _) bound
  exact ⟨a.trans d,b,c.trans e⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Backward.refl (s : TraceStates) (i : Nat) : Backward s i i := by
  intro u pos live l lo hi
  obtain rfl := Nat.le_antisymm lo hi
  exact ⟨rfl,live,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Backward.trans (left : Backward s i k) (right : Backward s k j)
    (bound : k ≤ j) : Backward s i j := by
  intro u pos live
  have last := right u pos live
  exact (left u pos (last k (Nat.le_refl _) bound).2.1).trans last bound

theorem Backward.visit (old : Backward s i j)
    (none : ∀ t p o u pos, t ≤ j → ¬ Hit s i t p o u pos) : Visit s i j :=
  fun u pos live => .inl ⟨old u pos live,fun t p o => none t p o u pos⟩

theorem Backward.other (old : Backward s i j) (other : nr s i ∉ [1,3]) :
    Visit s i j :=
  old.visit fun _ _ _ _ _ _ h => other h.number

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserves.refl (s : TraceStates) (i : Nat) : Preserves s i i :=
  fun fs => ⟨fs,Backward.refl s i⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserves.trans (left : Preserves s i k) (right : Preserves s k j)
    (bound : k ≤ j) : Preserves s i j := by
  intro fs
  obtain ⟨mid,before⟩ := left fs
  obtain ⟨last,after⟩ := right mid
  exact ⟨last,before.trans after bound⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Throughout.preserves (h : Throughout s i j) (order : i ≤ j) :
    Preserves s i j := by
  intro fs
  have fr := (h.interval order (Nat.le_refl _)).tables
  exact ⟨RamfsInv.of_agreeOn (FsRun.metadata_agreement (fr.mono fun _ hp => .inl hp)) fs,
    fun _ _ live => h.stable fs live⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserves.step (tables : Frame FsRun.TableBytes (s i).cpu.external (s (i+1)).cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains (s i).cpu.external (s (i+1)).cpu.external) :
    Preserves s i (i+1) := by
  refine Throughout.preserves ?_ (Nat.le_succ _)
  intro l lo hi
  obtain rfl : i = l := by omega
  exact ⟨tables,pool⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.user {p : Slot}
    (fr : Frame (UserRun.Stable p) (s i).cpu.external (s (i+1)).cpu.external) :
    Kept (s i).cpu.external (s (i+1)).cpu.external := by
  refine ⟨fr.mono ?_,fr.mono fun _ hp => .inr (.inr (.inr (.inl hp)))⟩
  intro q hq
  have bounds := FsRun.TableBytes.records hq
  unfold FsRun.Records at bounds
  left
  change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
  omega

end Kernel.Proofs.Direct.ProcessFileBytes
