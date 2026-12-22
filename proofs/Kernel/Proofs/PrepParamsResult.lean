import Kernel.Proofs.PrepParamsTags
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.PrepCopyMemory
import Kernel.Proofs.FillCycle

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {e : PlatformEnv} {m r : Ram} {a : Addr} {i : Nat}

theorem seed_pair (h : Bytes m a (e.bootSeed.data.toList.flatMap pair))
    (hi : i < e.bootSeed.size) :
    Bytes m (a + bump (2*i)) (pair (baByte e.bootSeed i)) := by
  have len : i < e.bootSeed.data.toList.length := by rw [Array.length_toList]; exact hi
  have split := List.take_append_drop i e.bootSeed.data.toList
  rw [← split, List.flatMap_append, List.drop_eq_getElem_cons len, List.flatMap_cons] at h
  have part := h.right.left
  rw [pairs_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt len),
    Array.getElem_toList] at part
  rw [baByte, dite_eq_left hi]
  exact part

structure Result (e : PlatformEnv) (m : Ram) : Prop where
  seed : Direct.Bytes m 0x123fef8 32 (baByte e.bootSeed)
  epoch : WordAt m 0x123ff18 e.bootEpochSec.toBitVec

theorem Result.frame (h : Result e m) (keep : Frame (Window 0x123fef8 40) m r) :
    Result e r := by
  refine ⟨h.seed.frame keep (by decide) ?_,h.epoch.frame keep ?_⟩
  · intro p hp
    unfold Window at *
    omega
  · intro i hi
    unfold Window
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

theorem seed_store (hi : i < 32) (old : Direct.Bytes m 0x123fef8 i (baByte e.bootSeed))
    {v : BitVec 8} (decoded : v = (baByte e.bootSeed i).toBitVec) :
    Direct.Bytes (memStore m (0x123fef8#64 + bump i) v) 0x123fef8 (i+1) (baByte e.bootSeed) := by
  rw [decoded]
  exact Fill.extend (a := 0x123fef8) (by simp only [BitVec.reduceToNat]; omega) old

theorem epoch_store (done : Direct.Bytes m 0x123fef8 32 (baByte e.bootSeed)) :
    Result e (memStore m 0x123ff18 e.bootEpochSec.toBitVec) := by
  refine ⟨done.frame (P := Window 0x123fef8 32) ?_ (by decide) (fun _ hp => hp),
    memStore_getElem?_self m 0x123ff18 e.bootEpochSec.toBitVec (by decide)⟩
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro p hp lo _
  change 0x123ff18 ≤ p.toNat at lo
  unfold Window at hp
  omega

end Kernel.Proofs.Direct.PrepParams
