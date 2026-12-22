import Kernel.Proofs.UserAccessStackDecode
import X86Proofs.Instructions.Pushf.Generated.Stack.Decode

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
    {ip : Addr} {n j w : Nat} {keep : Bool}

namespace FlagStack

def saved (w : Nat) (flags : Addr) : BitVec w :=
  Runtime.BitSlice.get (RFLAGS_Type.setVM (RFLAGS_Type.setRF flags 0) 0) 0 w

theorem image (hw : UserState.Hardware inst i s) (size : StackSize w) :
    (Instructions.Operations.PUSHF w).run s =
      (Instructions.Operations.PUSH w (saved w s.RFLAGS)).run s := by
  have mode := currentMode_run s (Walk.supported hw.machine.cr0).toProtectedModePaging
    hw.machine.lma
  unfold Instructions.Operations.PUSHF Instructions.Operations.PUSH
  simp only [size.valid,assert_of_true,pure_bind]
  spec_run_until [MonadState.get => get_run _, Current_Mode => mode, RSP => rsp_run _]
  symm
  spec_run_until [MonadState.get => get_run _, RSP => rsp_run _]
  unfold saved
  rfl

theorem pushRun (h : StackReady inst i s) (size : StackSize w) :
    StackRun i s (Instructions.Operations.PUSHF w) := by
  obtain ⟨r,regs,o,ev,ops,hc,f,run⟩ := h.push (saved w s.RFLAGS) size
  refine ⟨r,regs,o,ev,ops,hc,f,?_⟩
  intro z hz
  have eq : z.RFLAGS = s.RFLAGS := by obtain ⟨_,_,_,_,rfl⟩ := hz; rfl
  rw [image (variantHardware h.hardware hz) size,eq]
  exact run z hz

private def guarded (a : Addr) (lock : Bool) (tail : Prefix.SM Unit) : Prefix.SM Unit := do
  if lock then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := a })
  tail

omit inst in
private theorem check (a : Addr) (lock : Bool) {tail : Prefix.SM Unit}
    (run : StackRun i {s with Next_IP := a} tail) :
    StackForm i s a (guarded a lock tail) := by
  refine StackForm.ofRun lock ?_ run
  intro z _
  cases lock <;> rfl

theorem pushDefault (h : StackReady inst i s) (a : Addr)
    (osz : c.osz_prefix_present = false) (rex : c.rex_w = 0) :
    StackForm i s a (Instructions.PUSHFQ_0 a c) := by
  unfold Instructions.PUSHFQ_0
  rw [rex,osz]
  simp only [BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  exact check a c.lock_prefix_present (pushRun (h.next a) (w := 64) (.inr (.inr rfl)))

theorem pushSmall (h : StackReady inst i s) (a : Addr) (rex : c.rex_w = 0) :
    StackForm i s a (Instructions.PUSHF_2 a c) := by
  unfold Instructions.PUSHF_2
  rw [rex]
  simp only [BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  exact check a c.lock_prefix_present (pushRun (h.next a) (w := 16) (.inl rfl))

theorem pushWide (h : StackReady inst i s) (a : Addr) (rex : c.rex_w = 1) :
    StackForm i s a (Instructions.PUSHFQ_1 a c) := by
  unfold Instructions.PUSHFQ_1
  rw [rex]
  simp only [BitVec.reduceBEq,Bool.false_eq_true,↓reduceIte]
  exact check a c.lock_prefix_present (pushRun (h.next a) (w := 64) (.inr (.inr rfl)))

end FlagStack

theorem Opcode.pushFlags (op : Opcode i s false c ip 0x9c n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : FullReplay i s := by
  have h := (d.stackReady extra).after j
  have legacy := op.legacy.1.1.2.1
  have can : Canonical (BitVec.add ip 1#64) := Canonical.next (op.low d) (k := 1) (by decide)
  have bit : c.rex_w = 0 ∨ c.rex_w = 1 := (show ∀ b : BitVec 1, b = 0 ∨ b = 1 by decide) _
  rcases bit with rex|rex
  · cases osz : c.osz_prefix_present with
    | false =>
      refine op.stackStep d (.form can (FlagStack.pushDefault h _ osz rex)) ?_
      intro z hz
      have mode := d.mode.after hz j
      rw [decodeLegacy0_run_of_opcode9C _ _ _ _ legacy (op.read z hz) mode,
        decodeLegacy0Opcode9C_run_of_pushfq _ _ _ osz rex mode (features d.hardware.machine.env _)]
    | true =>
      refine op.stackStep d (.form can (FlagStack.pushSmall h _ rex)) ?_
      intro z hz
      have mode := d.mode.after hz j
      rw [decodeLegacy0_run_of_opcode9C _ _ _ _ legacy (op.read z hz) mode,
        decodeLegacy0Opcode9C_run_of_pushf _ _ _ osz rex mode (features d.hardware.machine.env _)]
  · refine op.stackStep d (.form can (FlagStack.pushWide h _ rex)) ?_
    intro z hz
    have mode := d.mode.after hz j
    rw [decodeLegacy0_run_of_opcode9C _ _ _ _ legacy (op.read z hz) mode,
      decodeLegacy0Opcode9C_run_of_pushfq_rexw _ _ _ rex mode (features d.hardware.machine.env _)]

end Kernel.Proofs.Direct.UserInstr
