import Kernel.Proofs.VisitTxFilterProbe
import Kernel.Proofs.IngressRunWord

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Direct.IngressFilter (shl_value and_value)

theorem fragmentBits (a b : BitVec 8) :
    ((((a.setWidth 16 &&& 0x3f) <<< 8)) ||| b.setWidth 16) =
      (((a.setWidth 16 <<< 8) ||| b.setWidth 16) &&& 0x3fff) := by
  bv_kernel

theorem fragmentPc (af : Bool) (f : ByteArray) :
    (if condHolds 5 (orSpec af ((((octet f 20).setWidth 16 &&& 0x3f) <<< 8))
        ((octet f 21).setWidth 16)).2 then (0x2066e8 : Addr) else 0x206612) =
      if loadBe16 f 20 &&& 0x3fff = 0 then 0x206612 else 0x2066e8 := by
  have word : ((((octet f 20).setWidth 16 &&& 0x3f) <<< 8) |||
      (octet f 21).setWidth 16) = (loadBe16 f 20 &&& 0x3fff).toBitVec := by
    rw [fragmentBits]
    simp only [loadBe16,octet,UInt16.toBitVec_and,UInt16.toBitVec_or,UInt16.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt16,UInt16.toBitVec_ofNat]
    rfl
  change (if !(((((octet f 20).setWidth 16 &&& 0x3f) <<< 8) |||
      (octet f 21).setWidth 16) == 0) then _ else _) = _
  rw [word]
  generalize loadBe16 f 20 &&& 0x3fff = v
  have eq : (v.toBitVec == 0) = true ↔ v = 0 := by rw [beq_iff_eq,← UInt16.toBitVec_inj]; rfl
  by_cases h : v = 0
  · rw [ite_eq_left h,eq.mpr h]; rfl
  · rw [ite_eq_right h,Bool.eq_false_iff.mpr (mt eq.mp h)]; rfl

variable {w : InitialWorld} {x : View} {f : ByteArray}

theorem fragment (ip : x.pc = 0x2065fb) (arg : Arguments f x) :
    Run w 6 x (fun y =>
      y.pc = (if loadBe16 f 20 &&& 0x3fff = 0 then 0x206612 else 0x2066e8) ∧
      KeepsRegs [0,2] x.regs y.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine step8 arg.packet ip2065fb (by decide) ip 20 (by omega) ?_ ?_
  · change x.regs[6] + 20 = buf + 20
    rw [arg.si]
  refine step8 arg.packet ip2065ff (by decide) rfl 21 (by omega) ?_ ?_
  · direct_regs [arg.si,bump]
  refine .low ⟨by decide,by decide,rfl⟩ ip206603 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206606 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206609 rfl trivial (fun _ => trivial) fun q => ?_
  refine jcc32 ip20660c 0x2066e8 0x206612 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,rfl⟩)
  · direct_regs [Direct.PrepMap.and32Imm8,Direct.PrepPci.shl32,Direct.EgressRun.or16,
      Direct.EgressRun.wordOp,and_value,shl_value,StatusFlags.ofRFLAGS_store,
      BitVec.setWidth_setWidth_of_le]
    exact fragmentPc (oracleBit q.oracle) f
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepMap.and32Imm8,Direct.PrepPci.shl32,Direct.EgressRun.or16,
      Direct.EgressRun.wordOp,Ne.symm ne.1,Ne.symm ne.2]

theorem protocol (ip : x.pc = 0x206612) (arg : Arguments f x) :
    Run w 2 x (fun y =>
      y.pc = (if PacketFilter.byteAt f 23 = 6 then 0x20661c else 0x2066e8) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine compare8 arg.packet ip (by decide) 23 (by omega) 23 6 (by decide +kernel)
    (by decide +kernel) arg.si ?_
  refine jcc32 ip206616 0x2066e8 0x20661c (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,octet]
  have eq : ((PacketFilter.byteAt f 23).toBitVec == 6) = true ↔
      PacketFilter.byteAt f 23 = 6 := by rw [beq_iff_eq,← UInt8.toBitVec_inj]; rfl
  by_cases h : PacketFilter.byteAt f 23 = 6
  · rw [ite_eq_left h,eq.mpr h]; rfl
  · rw [ite_eq_right h,Bool.eq_false_iff.mpr (mt eq.mp h)]; rfl

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
