import Kernel.Proofs.BorrowFormsResult
import Kernel.Proofs.SlotModel
import Kernel.Proofs.BorrowForms

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule Form.sbb64Imm8_ok
slot_rule Borrow.ip20876c

namespace Borrow

theorem ip208769 : Site 0x208769 (Form.cmp32 0xf9 1) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208770 : Site 0x208770 (Form.inc64 0x49 0xc4) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208773 : Site 0x208773 (Form.cmp64 0x4d 0xe5) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208776 : Site 0x208776 (Form.jcc32 4 0xee) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem poll_add (events : BitVec 32) (n : Addr) :
    (sbbSpec (cmpSpec events 1).CF n ((0xff : BitVec 8).signExtend 64)).1 =
      if events = 0 then n else n + 1 := by
  rw [Direct.Borrow.poll_count]
  change (if decide (events.toNat < 1) then n else n+1) = _
  have eq : events.toNat < 1 ↔ events = 0 := by
    rw [← BitVec.toNat_inj]
    change events.toNat < 1 ↔ events.toNat = 0
    omega
  simp only [decide_eq_true_eq,eq]

structure PollPost (x y : View) : Prop where
  pc : y.pc = if x.regs[13] = x.regs[12] + 1 then 0x20886a else 0x20877c
  count : y.regs[15] = if x.regs[1].setWidth 32 = 0 then x.regs[15] else x.regs[15] + 1
  index : y.regs[12] = x.regs[12] + 1
  keep : KeepsRegs [12,15] x.regs y.regs
  flags : y.flags = (cmpSpec x.regs[13] (x.regs[12]+1)).store x.flags
  ram : y.ram = x.ram

theorem poll_step {x : View} (pc : x.pc = 0x208769) : Cert 5 x (PollPost x) := by
  apply Cert.atPc pc
  slot_step ip208769 with []
  slot_step ip20876c with [Direct.Form.sbb64Imm8]
  slot_step ip208770 with []
  slot_step ip208773 with []
  refine Cert.jcc32 ip208776 0x20886a 0x20877c (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,?_,?_,?_,rfl,rfl⟩)
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
        ((cmpSpec x.regs[13] (x.regs[12]+1)).store x.flags)) then
        (0x20886a : Addr) else 0x20877c) = _
    simp only [StatusFlags.ofRFLAGS_store,condHolds_4,cmpSpec_ZF,beq_iff_eq]
  · rw [Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_self]
    exact poll_add _ _
  · rw [Vector.getElem_set_self]
    rfl
  · intro j hj k
    simp at k
    simp [Ne.symm k.1,Ne.symm k.2]

end Borrow
end Kernel.Proofs.Direct.SlotModel
