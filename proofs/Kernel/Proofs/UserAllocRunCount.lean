import Kernel.Proofs.MemoryExtra
import X86Proofs.Instructions.Dec.Generated.M.Step
import X86Proofs.Instructions.Add.Generated.MImm32.Step

namespace Kernel.Proofs.Direct.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

irq_rule X86Proofs.dec_m_step
irq_rule X86Proofs.add_m_imm32_step

def decMem64 (rex : UInt8) (am : AddrMode) : Form where
  bytes := rex :: 0xff :: am.modrm 1 :: am.tail
  book := record (3+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    let out := decSpec (StatusFlags.ofRFLAGS x.flags) (memLoad x.ram a 64)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem decMem64_ok (rex : UInt8) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (decMem64 rex am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 8 from g)
  have len : (decMem64 rex am).bytes.length = k := by simp [decMem64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.dec_m_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
    (by rw [sc]; exact (h.writable guard).mem)
  simp only [sc] at step
  let addr := am.addrAt s k
  let out := fun t : BusCpu => decSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    ((Operand.mem addr : Operand 64).read t)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 0 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · change (decSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 64)).2.store s.RFLAGS = _
    rw [rd,ea]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 0 _) ?_
    apply Eq.trans (bus_write _ _ _)
    change (Write.store (am.addrAt s k) (decSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 64)).1).bus s.external = _
    rw [rd,ea]; rfl

theorem decMem64_local (rex am) : Local (decMem64 rex am) := by
  apply Form.local_of_mem
  intro x m h g
  have wd : Inside Workspace (x.ea am (3+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64) (wd.mono fun _ => .inl)
  refine ⟨g,fun _ => ?_⟩
  simp only [decMem64]
  erw [rd]; rfl

def addMem64 (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form where
  bytes := rex :: 0x81 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (7+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (7+am.tail.length)) 8
  eval x _ :=
    let k := 7+am.tail.length
    let a := x.ea am k
    let out := addSpec (memLoad x.ram a 64) (v.signExtend 64)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem addMem64_ok (rex : UInt8) (am : AddrMode) (v : BitVec 32)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (addMem64 rex am v) := by
  intro inst _ _ s h _ hc g
  let k := 7+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 8 from g)
  have len : (addMem64 rex am v).bytes.length = k := by simp [addMem64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.add_m_imm32_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
    (by rw [sc]; exact (h.writable guard).mem)
  simp only [sc] at step
  let addr := am.addrAt s k
  let out := fun t : BusCpu => addSpec ((Operand.mem addr : Operand 64).read t) (v.signExtend 64)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 0 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · change (addSpec (memLoad s.external (am.addrAt s k) 64) (v.signExtend 64)).2.store s.RFLAGS = _
    rw [rd,ea]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 0 _) ?_
    apply Eq.trans (bus_write _ _ _)
    change (Write.store (am.addrAt s k)
      (addSpec (memLoad s.external (am.addrAt s k) 64) (v.signExtend 64)).1).bus s.external = _
    rw [rd,ea]; rfl

theorem addMem64_local (rex am v) : Local (addMem64 rex am v) := by
  apply Form.local_of_mem
  intro x m h g
  have wd : Inside Workspace (x.ea am (7+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (7+am.tail.length)) (n := 64) (wd.mono fun _ => .inl)
  refine ⟨g,fun _ => ?_⟩
  simp only [addMem64]
  erw [rd]; rfl

theorem ip2055e6 : Site 0x2055e6 (decMem64 0x48 (.base 7 (.d32 0x2f8))) :=
  ⟨decMem64_ok _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    decMem64_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip207b69 : Site 0x207b69 (addMem64 0x48 (.base 7 (.d32 0x2f8)) 0xfffffe00) :=
  ⟨addMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    addMem64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip207a4b : Site 0x207a4b (addMem64 0x49 (.base 15 (.d32 0x2f8)) 0x200) :=
  ⟨addMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    addMem64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.UserAlloc
