import Kernel.Proofs.SlotModel
import X86Proofs.Instructions.Sub.Generated.MR.Step

namespace Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

irq_rule X86Proofs.sub_m_r_step

def read8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x0f :: 0xb6 :: am.modrm r :: am.tail
  book := record (4+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (4+am.tail.length)) 1
  eval x _ :=
    let k := 4+am.tail.length
    let v := memLoad x.ram (x.ea am k) 8
    ⟨x.pc+BitVec.ofNat 64 k,x.put (Form.operandReg rex r) (v.setWidth 64),x.flags,.none⟩

theorem read8X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (read8X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  have len : (read8X rex r am).bytes.length = k := by simp [read8X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 8).setWidth 64) = _
  rw [rd,ea]; rfl

theorem read8X_local (rex r am) : Local (read8X rex r am) := by
  apply Form.local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (4+am.tail.length)) (n := 8) g
  refine ⟨g,fun _ => ?_⟩
  change Effect.mk _ (x.put (Form.operandReg rex r)
    ((memLoad m (x.ea am (4+am.tail.length)) 8).setWidth 64)) x.flags .none = _
  rw [rd]; rfl

def subMem32 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x29 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 4
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    let out := subSpec (memLoad x.ram a 32) ((x.reg (Form.operandReg rex r)).setWidth 32)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem subMem32_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (subMem32 rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (subMem32 rex r am).bytes.length = k := by simp [subMem32,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.sub_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
    (by rw [sc]; exact (h.writable guard).mem)
  simp only [sc] at step
  let addr := am.addrAt s k
  let out := fun t : BusCpu => subSpec
    ((Operand.mem addr : Operand 32).read t) ((Operand.reg (Form.operandReg rex r) : Operand 32).read t)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 0 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · change (subSpec (memLoad s.external (am.addrAt s k) 32)
      ((Operand.reg (Form.operandReg rex r) : Operand 32).read s)).2.store s.RFLAGS = _
    rw [rd,ea,Operand.read_reg32]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 0 _) ?_
    apply Eq.trans (bus_write _ _ _)
    change (Write.store (am.addrAt s k) (subSpec (memLoad s.external (am.addrAt s k) 32)
      ((Operand.reg (Form.operandReg rex r) : Operand 32).read s)).1).bus s.external = _
    rw [rd,ea,Operand.read_reg32]; rfl

theorem subMem32_local (rex r am) : Local (subMem32 rex r am) := by
  apply Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (3+am.tail.length)) 4 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 32)
    (guard.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [subMem32]
  erw [rd]; rfl

end Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
