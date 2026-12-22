import Kernel.Proofs.Registers
import Kernel.Proofs.MoveWide
import X86Proofs.Instructions.Lea.Step
import X86Proofs.Instructions.Cmov.Generated.RR.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

irq_rule X86Proofs.mov_r32_r32_step
irq_rule X86Proofs.mov_r64_imm64_step
irq_rule X86Proofs.mov_r64_imm32_step
irq_rule X86Proofs.lea_r64_step
irq_rule X86Proofs.cmov_r_r_step

def move32 (m : UInt8) : Form :=
  assign [0x89,m] (gprNumber 0 0 (modrmRm m)) fun x =>
    (x.reg (gprNumber 0 0 (modrmReg m))).setWidth 32

theorem move32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (move32 m) := by
  apply assign_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r32_r32_step s h m hm hc lo

def imm64 (rex op : UInt8) (v : Addr) : Form :=
  assign (rex :: op :: immBytes 64 v) (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)) fun _ => v

theorem imm64_ok (rex op : UInt8) (v : Addr)
    (hr : RexWPrefix rex.toBitVec) (hop : MovImmOpcode op) : Verified (imm64 rex op v) := by
  apply assign_ok (.inl rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r64_imm64_step s h rex op hr hop v hc lo

def signed32 (rex m : UInt8) (v : BitVec 32) : Form :=
  assign (rex :: 0xc7 :: m :: immBytes 32 v) (rmReg rex m) fun _ => v.signExtend 64

theorem signed32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (signed32 rex m v) := by
  apply assign_ok (.inl rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r64_imm32_step s h rex m hr hm hu v hc lo

def lea (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  assign (rex :: 0x8d :: am.modrm r :: am.tail) (operandReg rex r)
    fun x => x.ea am (3 + am.tail.length)

theorem lea_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (lea rex r am) := by
  apply assign_ok (.inl rfl)
  intro _ s h hc lo
  have len : (rex :: 0x8d :: am.modrm r :: am.tail).length = 3 + am.tail.length := by
    simp; omega
  rw [len] at lo ⊢
  have step := IRQ.Library.X86Proofs.lea_r64_step s h rex hr r am hv hx hb hc lo
  rw [effective] at step
  exact step

def cmov64 (rex : UInt8) (cc : BitVec 4) (m : UInt8) : Form :=
  assign [rex,0x0f,cmovOpcode cc,m] (srcReg rex m) fun x =>
    cmovSpec (condHolds cc (StatusFlags.ofRFLAGS x.flags))
      (x.reg (srcReg rex m)) (x.reg (rmReg rex m))

theorem cmov64_ok (rex : UInt8) (cc : BitVec 4) (m : UInt8)
    (hr : RexWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (cmov64 rex cc m) := by
  apply assign_ok (.inl rfl)
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmov_r_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) cc m hm hc lo
  simp only [sc,Operand.read_reg64] at step
  exact step

end Kernel.Proofs.Direct.Form
