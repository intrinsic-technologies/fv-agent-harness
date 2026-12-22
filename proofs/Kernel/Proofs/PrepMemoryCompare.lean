import Kernel.Proofs.PrepMapCompareSites
import Kernel.Proofs.PrepMapRead
import Kernel.Proofs.PrepMemorySpans

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def memReg32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Compare :=
  ⟨rex :: 0x39 :: am.modrm r :: am.tail,am,32,
    fun regs val => cmpSpec val (regs[gprIndex (Form.operandReg rex r)].setWidth 32)⟩

theorem memReg32X_raw (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Compare.Raw (memReg32X rex r am) := by
  intro _ _ _ s h bytes lo rd
  have len : (memReg32X rex r am).bytes.length = 3 + am.tail.length := by
    simp [memReg32X]; omega
  rw [len] at lo rd ⊢
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) bytes lo
    (by rw [sc]; exact rd)
  simp only [sc] at step
  exact step

def regMem32 (r : BitVec 3) (am : AddrMode) : Compare :=
  ⟨0x3b :: am.modrm r :: am.tail,am,32,
    fun regs val => cmpSpec (regs[gprIndex (gprNumber 0 0 r)].setWidth 32) val⟩

theorem regMem32_raw (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Compare.Raw (regMem32 r am) := by
  intro _ _ _ s h bytes lo rd
  have len : (regMem32 r am).bytes.length = 2 + am.tail.length := by
    simp [regMem32]; omega
  rw [len] at lo rd ⊢
  exact IRQ.Library.X86Proofs.cmp_r_m_step_data s h [] (by simp) (by simp)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy _ am hx hb).toSeg bytes lo rd

theorem ip20ab2b : Compare.Checked 0x20ab2b
    (memReg32X 0x46 0 (.sib 5 (some 9) 3 (.d32 0xffffff40))) :=
  ⟨memReg32X_raw _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel,by decide⟩

theorem ip20ab6a : Compare.Checked 0x20ab6a
    (Compare.imm32 (.base 5 (.d32 0xffffff6c)) 0x900000) :=
  ⟨Compare.imm32_raw _ _ (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel,by decide⟩

theorem ip20abb6 : Compare.Checked 0x20abb6 (regMem32 0 (.base 5 (.d8 0xd0))) :=
  ⟨regMem32_raw _ _ (by unfold AddrMode.Valid; decide) rfl rfl,by decide +kernel,by decide⟩

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m : Ram} {i j : Nat}

theorem endpoints {r : PhysRange} (fit : r.base.toNat + r.size ≤ 0x40000000) :
    (spanLo r).toNat = r.base.toNat ∧ (spanHi r).toNat = r.base.toNat + r.size := by
  have first : (spanLo r).toNat = r.base.toNat := by
    rw [spanLo,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  refine ⟨first,?_⟩
  rw [spanHi,BitVec.toNat_add,first,spanLen,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show r.size < 2^32 by omega),Nat.mod_eq_of_lt (by omega),Nat.add_comm]

theorem pair_branch (h : l.Valid w e m) (hi : i < 4+l.sources.length) (hj : j < i) :
    let curr := stackSpan l w i
    let prev := stackSpan l w j
    condHolds 3 (cmpSpec (spanLo prev) (spanHi curr)) = false →
      condHolds 3 (cmpSpec (spanLo curr) (spanHi prev)) = true := by
  have sep := stack_separate h hi hj
  have cur := endpoints (stack_bound h hi)
  have prev := endpoints (stack_bound h (Nat.lt_trans hj hi))
  dsimp only
  rw [atLeast,atLeast,cur.1,cur.2,prev.1,prev.2,decide_eq_false_iff_not,decide_eq_true_eq]
  exact sep.resolve_left

end Kernel.Proofs.Direct.PrepMemory
