import Kernel.Proofs.WordCompareRaw
import Kernel.Proofs.Guard

namespace Kernel.Proofs.Direct.WordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def imm8 (am : AddrMode) (v : BitVec 8) : Form := (Op.imm8 am v).form
def imm8X (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Form := (Op.imm8X rex am v).form
def memReg (r : BitVec 3) (am : AddrMode) : Form := (Op.memReg r am).form
def regMem (r : BitVec 3) (am : AddrMode) : Form := (Op.regMem r am).form

theorem imm8_ok (am : AddrMode) (v : BitVec 8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (imm8 am v) :=
  Op.Raw.verified (op := Op.imm8 am v) (imm8_raw am v hv hx hb)

theorem imm8X_ok (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (imm8X rex am v) :=
  Op.Raw.verified (op := Op.imm8X rex am v) (imm8X_raw rex am v hr hv hx hb)

theorem memReg_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (memReg r am) :=
  Op.Raw.verified (op := Op.memReg r am) (memReg_raw r am hv hx hb)

theorem regMem_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (regMem r am) :=
  Op.Raw.verified (op := Op.regMem r am) (regMem_raw r am hv hx hb)

theorem imm8_local (am v) : Local (imm8 am v) := (Op.imm8 am v).stable
theorem imm8X_local (rex am v) : Local (imm8X rex am v) := (Op.imm8X rex am v).stable
theorem memReg_local (r am) : Local (memReg r am) := (Op.memReg r am).stable
theorem regMem_local (r am) : Local (regMem r am) := (Op.regMem r am).stable

theorem ip208ef0 : Site 0x208ef0 (imm8 (.rip 0x421ae8) 1) :=
  ⟨imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,imm8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip205fcc : Site 0x205fcc (imm8 (.rip 0x4235bc) 2) :=
  ⟨imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,imm8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip205fda : Site 0x205fda (imm8 (.rip 0x4235b0) 0x3e) :=
  ⟨imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,imm8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip205fe8 : Site 0x205fe8 (imm8 (.rip 0x4235c6) 0x38) :=
  ⟨imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,imm8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209f0c : Site 0x209f0c (imm8 (.base 6 (.d8 4)) 0) :=
  ⟨imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,imm8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2066f5 : Site 0x2066f5 (regMem 3 (.base 7 (.d8 0x14))) :=
  ⟨regMem_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,regMem_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202140 : Site 0x202140 (imm8 (.sib 7 (some 1) 2 (.d32 0x308)) 0) :=
  ⟨imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,imm8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip202d20 : Site 0x202d20 (imm8X 0x41 (.sib 14 (some 0) 2 (.d32 0x308)) 0) :=
  ⟨imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,imm8X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202d60 : Site 0x202d60 (imm8X 0x41 (.sib 14 (some 1) 2 (.d32 0x308)) 0) :=
  ⟨imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,imm8X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202f30 : Site 0x202f30 (imm8 (.sib 7 (some 1) 2 (.d32 0x308)) 0) :=
  ⟨imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,imm8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem rip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {d : BitVec 32} {v : BitVec 8} (site : Site pc (imm8 (.rip d) v))
    (a next : Addr) (value : BitVec 16)
    (hd : pc + 8 + d.signExtend 64 = a) (hf : pc + 8 = next) (hv : v.signExtend 16 = value)
    (ip : x.pc = pc) (safe : Inside Inputs a 2)
    (cont : Cert n {x with pc := next, flags := (cmpSpec (memLoad x.ram a 16) value).store x.flags} Q) :
    Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change Inside Inputs (x.pc + 8 + d.signExtend 64) 2
    rw [ip,hd]; exact safe
  · change Cert n {x with pc := x.pc + 8, flags :=
      (cmpSpec (memLoad x.ram (x.pc + 8 + d.signExtend 64) 16) (v.signExtend 16)).store x.flags} Q
    rw [ip,hd,hf,hv]; exact cont

end Kernel.Proofs.Direct.WordCompare
