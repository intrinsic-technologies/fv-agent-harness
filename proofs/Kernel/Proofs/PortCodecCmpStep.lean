import Kernel.Proofs.PrepMapCompareSites

namespace Kernel.Proofs.Direct.PortCodec
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def cmpBytes (rex : UInt8) (r : BitVec 3) (am : AddrMode) : List UInt8 :=
  rex :: 0x3b :: am.modrm r :: am.tail

def regMem32 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : PrepMap.Compare :=
  ⟨cmpBytes rex r am,am,32,fun regs v =>
    cmpSpec (regs[gprIndex (Form.operandReg rex r)].setWidth 32) v⟩

theorem regMem32_raw (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    (regMem32 rex r am).Raw := by
  intro _ _ _ s h bytes lo rd
  have len : (regMem32 rex r am).bytes.length = 3 + am.tail.length := by
    simp [regMem32,cmpBytes]
    omega
  rw [len] at lo rd ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_r_m_step_data s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) bytes lo
    (by rw [sc]; exact rd)
  simp only [sc] at step
  exact step

theorem resetChecked : PrepMap.Compare.Checked 0x20b442
    (regMem32 0x42 0 (.abs (some 14) 2 0x20c524)) :=
  ⟨regMem32_raw _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, by decide +kernel, by decide⟩

theorem maskChecked : PrepMap.Compare.Checked 0x20b4d0
    (regMem32 0x42 0 (.abs (some 14) 2 0x20c544)) :=
  ⟨regMem32_raw _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, by decide +kernel, by decide⟩

theorem restoredChecked : PrepMap.Compare.Checked 0x20b56d
    (regMem32 0x42 0 (.abs (some 12) 2 0x20c524)) :=
  ⟨regMem32_raw _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, by decide +kernel, by decide⟩

theorem placedChecked : PrepMap.Compare.Checked 0x20b60d
    (regMem32 0x42 0 (.abs (some 14) 2 0x20c564)) :=
  ⟨regMem32_raw _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, by decide +kernel, by decide⟩

theorem relocateChecked : PrepMap.Compare.Checked 0x20ab35
    (regMem32 0x42 7 (.sib 5 (some 9) 3 (.d32 0xffffff44))) :=
  ⟨regMem32_raw _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, by decide +kernel, by decide⟩

end Kernel.Proofs.Direct.PortCodec
