import Kernel.Proofs.PortCodecCmpStep
import Kernel.Proofs.PrepPciImage
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine X86Proofs Kernel.Spec.GrubBoot
set_option autoImplicit false

structure Indexed (x : View) (am : AddrMode) (v : UInt32) : Prop where
  inside : Inside inRO (x.ea am 8) 4
  load : memLoad x.ram (x.ea am 8) 32 = v.toBitVec

variable {x : View} {i : Nat}

private theorem indexed (r : BitVec 4) (d : BitVec 32) (base : Nat)
    (hbase : 0x20c520 ≤ base ∧ base ≤ 0x20c560) (disp : d.signExtend 64 = bump (base + 4))
    (idx : x.reg (r.setWidth 5) = bump i) (hi : i < 5) (v : UInt32)
    (rd : memLoad x.ram (PrepPci.slot base (i+1)) 32 = v.toBitVec) :
    Indexed x (.abs (some r) 2 d) v := by
  have ea : x.ea (.abs (some r) 2 d) 8 = PrepPci.slot base (i+1) := by
    change (x.reg (r.setWidth 5) <<< 2) + d.signExtend 64 = _
    rw [disp,idx,BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 4 + BitVec.ofNat 64 (base+4) = _
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add, PrepPci.slot]
    congr 1
    omega
  constructor
  · rw [ea]
    have val : (PrepPci.slot base (i+1)).toNat = base + 4*(i+1) := addr_nat (by omega)
    refine ⟨by omega,by omega,?_⟩
    intro p lo up
    unfold inRO
    omega
  · rw [ea,rd]

variable [Kernel.Proofs.NetworkConfig]

theorem resetIndexed (code : Immutable x.ram) (hi : i < 5) (idx : x.regs[14] = bump i) :
    Indexed x (.abs (some 14) 2 0x20c524) (resetBars.getD (i+1) 0) :=
  indexed 14 _ 0x20c520 (by decide) rfl idx hi _ (PrepPci.reset_load code (by omega))

theorem maskIndexed (code : Immutable x.ram) (hi : i < 5) (idx : x.regs[14] = bump i) :
    Indexed x (.abs (some 14) 2 0x20c544) (masks.getD (i+1) 0) :=
  indexed 14 _ 0x20c540 (by decide) rfl idx hi _ (PrepPci.mask_load code (by omega))

theorem restoredIndexed (code : Immutable x.ram) (hi : i < 5) (idx : x.regs[12] = bump i) :
    Indexed x (.abs (some 12) 2 0x20c524) (resetBars.getD (i+1) 0) :=
  indexed 12 _ 0x20c520 (by decide) rfl idx hi _ (PrepPci.reset_load code (by omega))

theorem placedIndexed (code : Immutable x.ram) (hi : i < 5) (idx : x.regs[14] = bump i) :
    Indexed x (.abs (some 14) 2 0x20c564) (placed.getD (i+1) 0) :=
  indexed 14 _ 0x20c560 (by decide) rfl idx hi _ (PrepPci.placed_load code (by omega))

end Kernel.Proofs.Direct.PortCodec
