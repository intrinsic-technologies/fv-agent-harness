import Kernel.Proofs.PrepParamsCommand
import Kernel.Proofs.Image

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m r : Ram} {l : Loader} {w : InitialWorld} {e : PlatformEnv}
variable {xs ys : List UInt8} {a : Addr}

structure Bytes (m : Ram) (a : Addr) (xs : List UInt8) : Prop where
  lo : 4096 ≤ a.toNat
  hi : a.toNat + xs.length ≤ 2^30
  gap : a.toNat + xs.length ≤ 0xa0000 ∨ 0x100000 ≤ a.toNat
  separate : a.toNat + xs.length ≤ 0x1200000 ∨ 0x21a00000 ≤ a.toNat
  byte : ∀ i, i < xs.length → peek m (a + BitVec.ofNat 64 i) = xs[i]?

theorem Bytes.left (h : Bytes m a (xs ++ ys)) : Bytes m a xs := by
  obtain ⟨lo,hi,gap,sep,read⟩ := h
  rw [List.length_append] at hi gap sep
  refine ⟨lo,by omega,by omega,by omega,fun i lt => ?_⟩
  rw [read i (by rw [List.length_append]; omega),List.getElem?_append_left lt]

theorem Bytes.right (h : Bytes m a (xs ++ ys)) :
    Bytes m (a + BitVec.ofNat 64 xs.length) ys := by
  obtain ⟨lo,hi,gap,sep,read⟩ := h
  rw [List.length_append] at hi gap sep
  have off := addr_sum a xs.length (by omega)
  refine ⟨by omega,by omega,by omega,by omega,fun i lt => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, read _ (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem Bytes.frame (h : Bytes m a xs)
    (keep : Frame (fun p => p.toNat < 0x1200000 ∨ 0x21a00000 ≤ p.toNat) m r) :
    Bytes r a xs := by
  obtain ⟨lo,hi,gap,sep,read⟩ := h
  refine ⟨lo,hi,gap,sep,fun i lt => ?_⟩
  exact (keep _ (by dsimp only; rw [addr_sum _ _ (by omega)]; omega)).trans (read i lt)

theorem command_bytes (h : l.Valid w e m) : Bytes m l.cmd (l.command.data.toList ++ [0]) := by
  have n := h.commandLine.2.1
  have sz : (l.command.data.toList ++ [0]).length = l.command.size + 1 := by
    rw [List.length_append,Array.length_toList]
    rfl
  have high : KernelLinkMap.pinned.bssEndAddr.toNat = 0x62b000 := rfl
  obtain ⟨lo,hi,zones⟩ := h.commandLine.1
  dsimp only at lo hi zones
  refine ⟨lo,by omega,by omega,by omega,fun i lt => command_byte h (by omega)⟩

variable [Kernel.Proofs.NetworkConfig]

private theorem literal (im : Immutable m) (a : Nat) (tag : List UInt8)
    (lo : 0x20c3d6 ≤ a) (hi : a + tag.length ≤ 0x20c578)
    (source : (List.range tag.length).map (fun i => pinnedByte (a-0x1ff000+i)) = tag) :
    Bytes m (BitVec.ofNat 64 a) tag := by
  have eq := addr_nat (n := a) (by omega)
  refine ⟨by omega,by omega,by omega,by omega,fun i lt => ?_⟩
  have byte := peek_fixed_window (r := m) (a := a) (n := tag.length) (by omega) (by omega)
    (fun p x y => im p (.inr (by unfold inRO; omega)))
    (by intro j hj; unfold Kernel.Spec.Guarantees.configurable Kernel.Spec.Guarantees.filterOffset; omega) i lt
  have lookup := congrArg (fun x : List UInt8 => x[i]?) source
  simp only [List.getElem?_map, List.getElem?_eq_getElem
    (show i < (List.range tag.length).length by simpa using lt),
    List.getElem_range,Option.map_some] at lookup
  exact byte.trans lookup

theorem file_bytes (im : Immutable m) : Bytes m 0x20c3de fileTag :=
  literal im 0x20c3de fileTag (by decide) (by decide +kernel) (by decide +kernel)

theorem clock_bytes (im : Immutable m) : Bytes m 0x20c48a clockTag :=
  literal im 0x20c48a clockTag (by decide) (by decide +kernel) (by decide +kernel)

theorem time_bytes_ro (im : Immutable m) : Bytes m 0x20c4f7 timeTag :=
  literal im 0x20c4f7 timeTag (by decide) (by decide +kernel) (by decide +kernel)

theorem seed_bytes_ro (im : Immutable m) : Bytes m 0x20c518 seedTag :=
  literal im 0x20c518 seedTag (by decide) (by decide +kernel) (by decide +kernel)

omit [Kernel.Proofs.NetworkConfig] in
theorem seed_first (env : PlatformEnv) : (seedCmdToken env).data.toList[0]? = some 115 := by
  rw [seed_bytes,List.getElem?_append_left (by decide +kernel)]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Timed.first (h : Timed e xs) : xs[0]? = some 115 ∨ xs[0]? = some 101 := by
  cases h with
  | absent => exact .inl (seed_first e)
  | present digits =>
    right
    rw [List.append_assoc,List.append_assoc,List.getElem?_append_left (by decide +kernel)]
    rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Clocked.first (h : Clocked e xs) :
    xs[0]? = some 115 ∨ xs[0]? = some 101 ∨ xs[0]? = some 116 := by
  cases h with
  | absent tail => exact tail.first.imp_right Or.inl
  | present tail =>
    right; right
    rw [List.getElem?_append_left (by decide +kernel)]
    rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Timed.length (h : Timed e xs) (hs : e.bootSeed.size = 32) : 69 ≤ xs.length := by
  cases h with
  | absent => exact Nat.le_of_eq (seed_size hs).symm
  | present => rw [List.length_append, seed_size hs]; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Clocked.length (h : Clocked e xs) (hs : e.bootSeed.size = 32) : 69 ≤ xs.length := by
  cases h with
  | absent tail => exact tail.length hs
  | present tail => rw [List.length_append]; have := tail.length hs; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Command.length (h : Command e xs) (hs : e.bootSeed.size = 32) : 69 ≤ xs.length := by
  cases h with
  | absent tail => exact tail.length hs
  | present tail => rw [List.length_append]; have := tail.length hs; omega

end Kernel.Proofs.Direct.PrepParams
