import Kernel.Proofs.LocalForms

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def operandReg (rex : UInt8) (r : BitVec 3) := gprNumber 0 (rexR rex.toBitVec) r

def load64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x8b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.put (operandReg rex r) (memLoad x.ram a 64),x.flags,.none⟩

theorem load64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (load64 rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 8 from g)
  have len : (load64 rex r am).bytes.length = k := by
    simp [load64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
  let r' := operandReg rex r
  change Vector.set s.GPR (gprIndex r')
    (mergeGPR 64 (memLoad s.external (am.addrAt s k) 64) s.GPR[gprIndex r']) = _
  rw [rd,ea,mergeGPR_64]; rfl

theorem load64_local (rex r am) : Local (load64 rex r am) := by
  apply local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64) g
  refine ⟨g,fun _ => ?_⟩
  change Effect.mk _ (x.put (operandReg rex r)
    (memLoad m (x.ea am (3+am.tail.length)) 64)) x.flags .none = _
  rw [rd]; rfl

def store64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x89 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a (x.reg (operandReg rex r))⟩

theorem store64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (store64 rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 8 from g)
  have len : (store64 rex r am).bytes.length = k := by
    simp [store64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) ((Operand.reg (operandReg rex r) : Operand 64).read s)).bus
    s.external = _
  rw [ea,Operand.read_reg64]; rfl

theorem store64_local (rex r am) : Local (store64 rex r am) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Kernel.Proofs.Direct.Form
