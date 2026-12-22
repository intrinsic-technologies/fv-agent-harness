import Kernel.Proofs.UserCopyRunLeaf
import Kernel.Proofs.UserCopyRunGeometry
import Kernel.Proofs.UserMapRunLookup
import Kernel.Proofs.PrepParamsByteRegs
import X86Proofs.Instructions.Add.Generated.AccImm32.Step

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

irq_rule X86Proofs.add_rax_imm32_step

def addRax (rex : UInt8) (v : BitVec 32) : Form :=
  Form.alu (rex :: 0x05 :: immBytes 32 v) 0 0 fun x _ =>
    addSpec x.regs[0] (v.signExtend 64)

theorem addRax_ok (rex : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec) :
    Verified (addRax rex v) := by
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.add_rax_imm32_step s h rex v hr hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem ip207dc6 : Site 0x207dc6 (addRax 0x48 0xfc000000) :=
  ⟨addRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem test_mode (pc : Addr) (h : pc = 0x207d52 ∨ pc = 0x207e2f) :
    Site pc (PrepMap.test32 0xc9) := by
  refine ⟨PrepMap.test32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    ?_,by intro s t; rfl⟩
  rcases h with rfl | rfl <;> decide +kernel

theorem set_mode (pc : Addr) (h : pc = 0x207d54 ∨ pc = 0x207e31) :
    Site pc (PrepCert.Form.setByte 5 0xc1) := by
  refine ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 5 0xc1 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),?_,by intro s t; rfl⟩
  rcases h with rfl | rfl <;> decide +kernel

def mode (x : View) := (x.regs[1].setWidth 32) != 0

def modePC (huge : Bool) : Addr := if huge then 0x207e2f else 0x207d52
def alignPC (huge : Bool) : Addr := if huge then 0x207e34 else 0x207d57

structure Table (huge : Bool) (i : Fin 16) (s : Addr) (x y : View) : Prop extends Fixed s x y where
  va : y.regs[6] = x.regs[6]
  endVA : y.regs[2] = x.regs[2]
  addr : y.regs[7] = base huge i
  ax : y.regs[0] = if huge then 0xfffffffffffffff2 else 0
  zero : huge = true → y.regs[8] = 0

variable {s ret : Addr} {x y : View} {i : Fin 16} {huge : Bool}

theorem small_table (pc : y.pc = 0x207d26) (a : Selected s x y)
    (index : x.regs[7] = bump i.val) (data : UserMap.LayoutWords y.ram) :
    Cert 9 y (fun z => Table false i s x z ∧ z.pc = modePC false ∧ z.regs[1] = x.regs[1]) := by
  have input := SlotInit.slot_input i
  have mov := SlotInit.move_low (k := i.val) (by omega)
  have low := SlotInit.high i (p := 3) (by decide)
  simp [SlotMap.table] at low
  have slot : y.regs[7] = bump i.val := by rw [a.slot,index,mov]
  have root : memLoad y.ram (0x20d120#64 + BitVec.ofNat 64 (8*i.val)) 64 = c6iMetalLayout.slotPml4 i := (data.slot i).read
  apply Cert.atPc pc
  leaf_table [slot,SlotInit.slot_add,root,low,SlotInit.test_z]
  apply Cert.done
  refine ⟨⟨⟨?_,a.mem,?_⟩,?_,?_,?_,?_,by intro h; contradiction⟩,rfl,?_⟩
  · simp [a.sp]
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simp [a.va]
  · simp [a.endVA]
  · simp [base,SlotMap.table]
  · simp [Form.xor_self]
  · simp [a.mode]

theorem mode_test (af : Bool) (w : BitVec 32) :
    condHolds 5#4 (testSpec af w w) = (w != 0) := by
  change ((w &&& w) != 0) = _
  rw [BitVec.and_self]

theorem prepare (pc : y.pc = modePC huge) (a : Table huge i s x y)
    (arg : y.regs[1] = x.regs[1]) :
    Cert 2 y (fun z => Table huge i s x z ∧ z.pc = alignPC huge ∧
      z.regs[1].setWidth 8 = if mode x then 1 else 0) := by
  apply Cert.atPc pc
  cases huge
  case' false =>
    reg_step (test_mode 0x207d52 (.inl rfl)) with [PrepMap.test32,arg]
    reg_step (set_mode 0x207d54 (.inl rfl)) with [PrepCert.Form.setByte,PrepParams.byteWrite]
  case' true =>
    reg_step (test_mode 0x207e2f (.inr rfl)) with [PrepMap.test32,arg]
    reg_step (set_mode 0x207e31 (.inr rfl)) with [PrepCert.Form.setByte,PrepParams.byteWrite]
  all_goals
    apply Cert.done
    refine ⟨⟨⟨?_,a.mem,?_⟩,?_,?_,?_,?_,?_⟩,rfl,?_⟩
    · simp [a.sp]
    · intro j hj free
      have eq := a.regs j hj free
      simp at free
      simp (disch := omega) [eq]
    · simp [a.va]
    · simp [a.endVA]
    · simp [a.addr]
    · simpa using a.ax
    · intro h; simpa using a.zero h
    · simp [PrepParams.low_byte,setccSpec,mode_test,mode]

end Kernel.Proofs.Direct.UserCopy.Leaf
