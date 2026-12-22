import Kernel.Proofs.DirectRegs
import X86Proofs.Instructions.Mov.Generated.M8R8.Step
import X86Proofs.Instructions.Movzx.Generated.RM8.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

irq_rule X86Proofs.mov_m8_r8_step
irq_rule X86Proofs.movzx_r_m8_step_data

def store8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x88 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a ((x.reg (operandReg rex r)).setWidth 8)⟩

theorem store8X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (store8X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 1 from g)
  have len : (store8X rex r am).bytes.length = k := by
    simp [store8X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.mov_m8_r8_step s a [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (by rw [sc]; exact .inl rfl)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (operandReg rex r)).setWidth 8)).bus
    s.external = _
  rw [ea]; rfl

theorem store8X_local (rex r am) : Local (store8X rex r am) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def store8 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x88 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (2+am.tail.length)) 1
  eval x _ :=
    let k := 2+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (x.ea am k) ((x.reg (gprNumber 0 0 r)).setWidth 8)⟩

theorem store8_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (hs : (gprNumber 0 0 r).toNat < 4) :
    Verified (store8 r am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 1 from g)
  have len : (store8 r am).bytes.length = k := by
    simp [store8,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m8_r8_step s a [] (by simp) (by decide)
    rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (.inr hs) (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 8)).bus s.external = _
  rw [ea]; rfl

theorem store8_local (r am) : Local (store8 r am) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

def read8 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x0f :: 0xb6 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    let v := memLoad x.ram (x.ea am k) 8
    ⟨x.pc+BitVec.ofNat 64 k,x.put (gprNumber 0 0 r) (v.setWidth 64),x.flags,.none⟩

theorem read8_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (read8 r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  have len : (read8 r am).bytes.length = k := by
    simp [read8,k]; omega
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 8).setWidth 64) = _
  rw [rd,ea]; rfl

theorem read8_local (r am) : Local (read8 r am) := by
  apply local_of_mem
  intro x m fr g
  refine ⟨g,fun sample => ?_⟩
  have rd := fr.load (a := x.ea am (3+am.tail.length)) (n := 8) g
  let a := x.ea am (3+am.tail.length)
  rw [show (read8 r am).eval {x with ram := m} sample =
      Effect.mk (x.pc + BitVec.ofNat 64 (3+am.tail.length))
        (x.put (gprNumber 0 0 r) ((memLoad m a 8).setWidth 64)) x.flags .none from rfl]
  unfold a; rw [rd]; rfl

end Kernel.Proofs.Direct.Form
