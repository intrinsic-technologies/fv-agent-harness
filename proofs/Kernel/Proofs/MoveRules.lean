import Kernel.Proofs.Instruction

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def load32 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x8b :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    let v := memLoad x.ram (x.ea am k) 32
    ⟨x.pc+BitVec.ofNat 64 k,x.put (gprNumber 0 0 r) (v.setWidth 64),x.flags,.none⟩

theorem load32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (load32 r am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  have len : (load32 r am).bytes.length = k := by
    simp [load32,k]; omega
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
  rw [rd,ea]; rfl

def store32 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x89 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (x.ea am k) ((x.reg (gprNumber 0 0 r)).setWidth 32)⟩

theorem store32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (store32 r am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (store32 r am).bytes.length = k := by
    simp [store32,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m_r_step s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 32)).bus s.external = _
  rw [ea]; rfl

def storeImm (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form where
  bytes := rex :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (7+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (7+am.tail.length)) 8
  eval x _ :=
    let k := 7+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 64)⟩

theorem storeImm_ok (rex : UInt8) (am : AddrMode) (v : BitVec 32)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (storeImm rex am v) := by
  intro inst _ _ s h _ hc g
  let k := 7+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 8 from g)
  have len : (storeImm rex am v).bytes.length = k := by
    simp [storeImm,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m64_imm32_step s a rex hr am hv hx hb v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 64)).bus s.external = _
  rw [ea]; rfl

end Kernel.Proofs.Direct.Form
