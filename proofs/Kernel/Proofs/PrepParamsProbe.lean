import Kernel.Proofs.PrepParamsTags
import Kernel.Proofs.PrepParamsBranches

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m r : Ram} {a b : Addr} {xs ys : List UInt8} {x y : UInt8}
variable {e : PlatformEnv} {n : Nat} {matched : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.first (h : Bytes m a xs) (eq : xs[0]? = some x) : Bytes m a [x] := by
  cases xs with
  | nil => contradiction
  | cons z zs =>
    obtain rfl := Option.some.inj (show some z = some x from eq)
    exact Bytes.left (xs := [z]) (ys := zs) h

inductive Probe (m : Ram) (a b : Addr) : Nat → Bool → Prop
  | same {tag : List UInt8} (left : Bytes m a tag) (right : Bytes m b tag)
      (pos : 0 < tag.length) : Probe m a b tag.length true
  | miss {n : Nat} {x y : UInt8} (left : Bytes m a [x]) (right : Bytes m b [y])
      (pos : 0 < n) (different : x ≠ y) : Probe m a b n false

theorem Probe.file_hit (im : Immutable m) (h : Bytes m a (fileTag ++ xs)) :
    Probe m a 0x20c3de 17 true :=
  .same h.left (file_bytes im) (by decide +kernel)

theorem Probe.file_miss (im : Immutable m) (h : Bytes m a xs) (rest : Clocked e xs) :
    Probe m a 0x20c3de 17 false := by
  have right := (file_bytes im).first (x := 47) rfl
  rcases rest.first with eq | eq | eq <;>
    exact .miss (h.first eq) right (by decide) (by decide)

theorem Probe.clock_hit (im : Immutable m) (h : Bytes m a (clockTag ++ xs)) :
    Probe m a 0x20c48a 13 true :=
  .same h.left (clock_bytes im) (by decide +kernel)

theorem Probe.clock_miss (im : Immutable m) (h : Bytes m a xs) (rest : Timed e xs) :
    Probe m a 0x20c48a 13 false := by
  have right := (clock_bytes im).first (x := 116) rfl
  rcases rest.first with eq | eq <;>
    exact .miss (h.first eq) right (by decide) (by decide)

theorem Probe.time_hit (im : Immutable m)
    (h : Bytes m a (timeTag ++ xs ++ [32] ++ (seedCmdToken e).data.toList)) :
    Probe m a 0x20c4f7 6 true :=
  .same h.left.left.left (time_bytes_ro im) (by decide +kernel)

theorem Probe.time_miss (im : Immutable m) (h : Bytes m a (seedCmdToken e).data.toList) :
    Probe m a 0x20c4f7 6 false :=
  .miss (h.first (seed_first e)) ((time_bytes_ro im).first (x := 101) rfl) (by decide) (by decide)

theorem Probe.seed_hit (im : Immutable m) (h : Bytes m a (seedCmdToken e).data.toList) :
    Probe m a 0x20c518 5 true ∧
    Bytes m (a + 5) (e.bootSeed.data.toList.flatMap pair) := by
  rw [seed_bytes] at h
  exact ⟨.same h.left (seed_bytes_ro im) (by decide +kernel),h.right⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem mismatch (ne : x ≠ y) :
    condHolds 5 (cmpSpec x.toBitVec y.toBitVec) = true ∧
    (subSpec (x.toBitVec.setWidth 32) (y.toBitVec.setWidth 32)).1 ≠ 0 := by
  have diff : x.toBitVec ≠ y.toBitVec := fun eq => ne (UInt8.toBitVec_inj.mp eq)
  constructor
  · rw [neq_branch,beq_eq_false_iff_ne.mpr diff]; rfl
  · intro eq
    have equal : x.toBitVec.setWidth 32 = y.toBitVec.setWidth 32 := by
      change x.toBitVec.setWidth 32 - y.toBitVec.setWidth 32 = 0 at eq
      simpa using BitVec.sub_eq_iff_eq_add.mp eq
    apply diff
    apply BitVec.eq_of_toNat_eq
    have num := congrArg BitVec.toNat equal
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := x.toBitVec.isLt; omega),
        Nat.mod_eq_of_lt (by have := y.toBitVec.isLt; omega)] at num
    exact num

end Kernel.Proofs.Direct.PrepParams
