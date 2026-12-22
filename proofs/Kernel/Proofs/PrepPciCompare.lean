import Kernel.Proofs.PrepPciImage
import Kernel.Proofs.PrepPciTopology
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.PrepPci

open X86.Machine X86Proofs Kernel.Spec.Platform Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m : Ram} {h : Hardware} {i : Nat}

theorem low_eax (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  bv_kernel

theorem low_ax (x : BitVec 32) : (x.setWidth 64).setWidth 16 = x.extractLsb' 0 16 := by
  bv_kernel

theorem low_al (x : BitVec 32) : (x.setWidth 64).setWidth 8 = x.extractLsb' 0 8 := by
  bv_kernel

theorem equal_branch {n} (x y : BitVec n) :
    condHolds 4 (cmpSpec x y) = (x == y) := cmpSpec_ZF x y

theorem command_branch (h : Hardware) :
    condHolds 4 (cmpSpec ((((commandState 6).read h).toBitVec.setWidth 64).setWidth 16)
      ((6#8).signExtend 16)) = true := by
  have eq : ((commandState 6).read h).toUInt16 = 6 := readCommand (h := h) (commandState 6)
  have low := congrArg UInt16.toBitVec eq
  rw [UInt32.toBitVec_toUInt16] at low
  rw [equal_branch,beq_iff_eq,low_ax]
  exact low

theorem sibling_branch (x : UInt32) :
    condHolds 4 (cmpSpec ((x.toBitVec.setWidth 64).setWidth 16) ((0xff#8).signExtend 16)) =
      true ↔ x.toBitVec.extractLsb' 0 16 = 0xffff := by
  rw [equal_branch,beq_iff_eq,low_ax]
  rfl

def Sized (h : Hardware) (n : Nat) : Prop :=
  ∀ j, j < n → (barState j h.barMasks).read h = masks.getD j 0

theorem first_mask :
    condHolds 5 (cmpSpec ((((barState 0 h.barMasks).read h).toBitVec.setWidth 64).setWidth 32)
      0xffffe000) = false ↔ Sized h 1 := by
  rw [neq_branch,low_eax,show ∀ b : Bool, ((!b) = false) ↔ b = true by decide,beq_iff_eq]
  constructor
  · intro eq j hj
    obtain rfl : j = 0 := by omega
    exact UInt32.toBitVec_inj.mp eq
  · exact fun ok => congrArg UInt32.toBitVec (ok 0 (by decide))

theorem bar_next (i : Nat) :
    (barAddr i).toBitVec + 4#32 = (barAddr (i+1)).toBitVec := by
  change BitVec.ofNat 32 (0x80300010+4*i) + BitVec.ofNat 32 4 =
    BitVec.ofNat 32 (0x80300010+4*(i+1))
  rw [← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

end Kernel.Proofs.Direct.PrepPci
