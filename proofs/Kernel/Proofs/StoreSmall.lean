import Kernel.Proofs.DirectBytes
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

irq_rule X86Proofs.mov_m8_imm8_prefix_step
irq_rule X86Proofs.mov_m32_imm32_step

def storeImm8 (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Form where
  bytes := rex :: 0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 v)
  book := record (4+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (4+am.tail.length)) 1
  eval x _ :=
    let k := 4+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 8)⟩

theorem storeImm8_ok (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (storeImm8 rex am v) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 1 from g)
  have len : (storeImm8 rex am v).bytes.length = k := by
    simp [storeImm8,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.mov_m8_imm8_prefix_step s a [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 8)).bus s.external = _
  rw [ea]; rfl

theorem storeImm8_local (rex am v) : Local (storeImm8 rex am v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def storeImm32 (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form where
  bytes := rex :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (7+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (7+am.tail.length)) 4
  eval x _ :=
    let k := 7+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 32)⟩

theorem storeImm32_ok (rex : UInt8) (am : AddrMode) (v : BitVec 32)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (storeImm32 rex am v) := by
  intro inst _ _ s h _ hc g
  let k := 7+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (storeImm32 rex am v).bytes.length = k := by
    simp [storeImm32,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m32_imm32_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 32)).bus s.external = _
  rw [ea]; rfl

theorem storeImm32_local (rex am v) : Local (storeImm32 rex am v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Kernel.Proofs.Direct.Form
