import Kernel.Proofs.SlotModel
import X86Proofs.Instructions.Add.Generated.MR.Step

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

irq_rule X86Proofs.add_m_r_step

def addReg64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x01 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    let out := addSpec (memLoad x.ram a 64) (x.reg (Direct.Form.operandReg rex r))
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem addReg64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (addReg64 rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 8 from g)
  have len : (addReg64 rex r am).bytes.length = k := by simp [addReg64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have wr := CpuInput.writable h guard
  have step := IRQ.Library.X86Proofs.add_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact wr) (by rw [sc]; exact wr.mem)
  simp only [sc] at step
  let addr := am.addrAt s k
  let out := fun t : BusCpu => addSpec
    ((Operand.mem addr : Operand 64).read t) ((Operand.reg (Direct.Form.operandReg rex r) : Operand 64).read t)
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 0 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    change (addSpec (memLoad s.external (am.addrAt s k) 64)
      ((Operand.reg (Direct.Form.operandReg rex r) : Operand 64).read s)).2.store s.RFLAGS = _
    rw [rd,ea,Operand.read_reg64]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 0 _) ?_
    apply Eq.trans (bus_write _ _ _)
    have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    change (Direct.Write.store (am.addrAt s k) (addSpec (memLoad s.external (am.addrAt s k) 64)
      ((Operand.reg (Direct.Form.operandReg rex r) : Operand 64).read s)).1).bus s.external = _
    rw [rd,ea,Operand.read_reg64]; rfl

theorem addReg64_local (rex r am) : Local (addReg64 rex r am) := by
  apply Direct.Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (3+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64) (guard.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [addReg64]
  erw [rd]; rfl

theorem ip202843 : Site 0x202843 (addReg64 0x49 0 (.base 14 (.d8 16))) :=
  ⟨addReg64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    addReg64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
