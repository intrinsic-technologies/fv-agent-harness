import Kernel.Proofs.PrepMemoryCompare
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap PrepParams

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {w : InitialWorld} {l : Loader} {m : Ram} {i : Nat} {a : Addr} {b : ByteArray}

theorem descriptor_pair (x : Module l w m i a b) :
    Stored m (descriptor l i) ⟨a,b.size⟩ := by
  have lim : (descriptor l i).toNat + 16 ≤ 0x40000000 := safe_bound x.descriptor_safe
  constructor
  · rw [load32 m (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [spanLo_value x.safe]
    exact x.start
  · have bound : (descriptor l i + 4).toNat + 4 ≤ 2^30 := by
      simp only [BitVec.toNat_add, BitVec.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [load32 m bound]
    apply BitVec.eq_of_toNat_eq
    rw [spanHi_value x.safe]
    exact x.stop

theorem descriptor_ea (l : Loader) (i : Nat) :
    l.mods + (bump (8*i) <<< 1) = descriptor l i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change l.mods + BitVec.ofNat 64 (8*i) * BitVec.ofNat 64 2 = _
  rw [← BitVec.ofNat_mul,show 8*i*2 = 16*i by omega]
  rfl

theorem descriptor_nonempty (x : Module l w m i a b) :
    condHolds 5 (cmpSpec (spanHi ⟨a,b.size⟩) (spanLo ⟨a,b.size⟩)) = true ↔ b.size ≠ 0 := by
  have eq : spanHi ⟨a,b.size⟩ = spanLo ⟨a,b.size⟩ ↔ b.size = 0 := by
    constructor
    · intro he
      have val := congrArg BitVec.toNat he
      rw [spanHi_value x.safe,spanLo_value x.safe] at val
      change a.toNat + b.size = a.toNat at val
      omega
    · intro he
      rw [he]
      exact BitVec.zero_add _
  rw [neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,Ne,eq]

theorem diff_size (a : Addr) (n : Nat) :
    spanHi ⟨a,n⟩ - spanLo ⟨a,n⟩ = BitVec.ofNat 32 n := by
  rw [spanHi,BitVec.add_sub_cancel]
  rfl

def Checks (i : Nat) (r : PhysRange) : Prop :=
  let lo := spanLo r
  let hi := spanHi r
  condHolds 2 (cmpSpec lo 0x100000) = false ∧
  condHolds 6 (subSpec hi lo).2 = false ∧
  condHolds 7 (cmpSpec (hi - lo) (BitVec.ofNat 32 (limit i))) = false ∧
  (condHolds 7 (cmpSpec lo 0x803fff) = false → condHolds 7 (cmpSpec hi 0x803000) = false)

theorem checks (hw : valid w) (x : Module l w m i a b) (ne : b.size ≠ 0) :
    Checks i ⟨a,b.size⟩ := by
  have lo := x.lo
  have lim := (limits hw x).1
  have bound : limit i < 2^32 := by
    unfold limit
    split <;> decide
  have sep : 0x804000 ≤ a.toNat ∨ a.toNat+b.size ≤ 0x803000 := x.stage
  unfold Checks
  dsimp only
  rw [show (subSpec (spanHi ⟨a,b.size⟩) (spanLo ⟨a,b.size⟩)).2 =
        cmpSpec (spanHi ⟨a,b.size⟩) (spanLo ⟨a,b.size⟩) from rfl,
    diff_size]
  simp only [cmp_jb,cmp_jbe,cmp_ja,decide_eq_false_iff_not,spanLo_value x.safe,
    spanHi_value x.safe,BitVec.toNat_ofNat,BitVec.reduceToNat,
    Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (show b.size < 2^32 by omega)]
  omega

theorem offset_check {i : Nat} (hi : i < 4) (k : Nat) (hk : k < 4) :
    condHolds 4 (cmpSpec (bump (8*i)) (bump (8*k))) = decide (i = k) := by
  have eq : bump (8*i) = bump (8*k) ↔ i = k := by
    rw [bump,bump,addr_eq,addr_nat (by omega),addr_nat (by omega)]
    omega
  rw [cmp_je]
  by_cases h : i = k
  · simp [h]
  · simp [mt eq.mp h,h]

end Kernel.Proofs.Direct.PrepMemory
