import Kernel.Proofs.RegisterExtra
import Kernel.Proofs.StoreSmall
import X86Proofs.Instructions.MovStore.Step
import X86Proofs.Instructions.Sub.Generated.Imm32.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

irq_rule X86Proofs.mov_m8_imm8_step
irq_rule X86Proofs.mov_m16_imm16_step
irq_rule X86Proofs.sub_r64_imm32_step

def subImm32 (rex m : UInt8) (v : BitVec 32) : Form :=
  alu (rex :: 0x81 :: m :: immBytes 32 v) (rmReg rex m) 0 fun x _ =>
    subSpec (x.reg (rmReg rex m)) (v.signExtend 64)

theorem subImm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 5) : Verified (subImm32 rex m v) := by
  apply alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.sub_r64_imm32_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem subImm32_local (rex m v) : Local (subImm32 rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def legacyStoreImm8 (am : AddrMode) (v : BitVec 8) : Form where
  bytes := 0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 v)
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 8)⟩

theorem legacyStoreImm8_ok (am : AddrMode) (v : BitVec 8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (legacyStoreImm8 am v) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 1 from g)
  have len : (legacyStoreImm8 am v).bytes.length = k := by
    simp [legacyStoreImm8,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m8_imm8_step s a am hv hx hb v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 8)).bus s.external = _
  rw [ea]; rfl

theorem legacyStoreImm8_local (am v) : Local (legacyStoreImm8 am v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def legacyStoreImm16 (am : AddrMode) (v : BitVec 16) : Form where
  bytes := 0x66 :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 16 v)
  book := record (5+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (5+am.tail.length)) 2
  eval x _ :=
    let k := 5+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 16)⟩

theorem legacyStoreImm16_ok (am : AddrMode) (v : BitVec 16) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (legacyStoreImm16 am v) := by
  intro inst _ _ s h _ hc g
  let k := 5+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 2 from g)
  have len : (legacyStoreImm16 am v).bytes.length = k := by
    simp [legacyStoreImm16,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m16_imm16_step s a am hv hx hb v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 16)).bus s.external = _
  rw [ea]; rfl

theorem legacyStoreImm16_local (am v) : Local (legacyStoreImm16 am v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def legacyStoreImm32 (am : AddrMode) (v : BitVec 32) : Form where
  bytes := 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (6+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (6+am.tail.length)) 4
  eval x _ :=
    let k := 6+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 32)⟩

theorem legacyStoreImm32_ok (am : AddrMode) (v : BitVec 32) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (legacyStoreImm32 am v) := by
  intro inst _ _ s h _ hc g
  let k := 6+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (legacyStoreImm32 am v).bytes.length = k := by
    simp [legacyStoreImm32,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m32_imm32_step s a [] (by simp) (by decide)
    rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 32)).bus s.external = _
  rw [ea]; rfl

theorem legacyStoreImm32_local (am v) : Local (legacyStoreImm32 am v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Kernel.Proofs.Direct.Form
