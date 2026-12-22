import Kernel.Proofs.PrepMsrUserInstrPushf
import Kernel.Proofs.PrepMsrUserInstrPopf
import Kernel.Proofs.UserInstrImmByte
import X86Proofs.Instructions.Popf.Generated.Stack.Decode

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
    {ip : Addr} {n j w : Nat} {keep : Bool} {x : BitVec 8}

namespace FlagStack

theorem wideDecoder (ip : Addr) (osz : c.osz_prefix_present = true)
    (rex : c.rex_w = 1) (mode : In64BitMode z) (hf : DecoderFeatures z) :
    (Decode_Legacy_0_Opcode_9D ip c).run z =
      (Instructions.POPFQ (BitVec.add ip 1#64) c).run z := by
  have select : Select_Legacy_0_Opcode_9D c true 0 = .ok 2 := by
    unfold Select_Legacy_0_Opcode_9D
    rw [osz,rex]
    rfl
  unfold Decode_Legacy_0_Opcode_9D
  decoder_select z mode hf [] select
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := z) rfl).trans ?_
  exact specM_bind_pure_unit_run _ z

def result (s : BusCpu) (a : Addr) (lock : Bool) (act : Prefix.SM Unit) :
    Result Unit × BusCpu :=
  if lock then (.error Prefix.ud,s) else act.run {s with Next_IP := a}

omit inst in
private theorem checkPop (s : BusCpu) (a : Addr) (lock : Bool) (act : Prefix.SM Unit) :
    (do
      if lock then
        liftM Report_Invalid_Opcode
      modify ({ · with Next_IP := a })
      act : Prefix.SM Unit).run s = result s a lock act := by
  cases lock <;> rfl

theorem decode (op : Opcode i s false c ip 0x9d n j keep) (d : DecoderState inst i s) :
    ∃ w : Nat, (w = 16 ∨ w = 64) ∧ ∀ z, Prefix.Variant i s z →
      (decoder false ip c).run (afterFetches z n) =
        some (result (afterFetches z j) (BitVec.add ip 1#64) c.lock_prefix_present
          (Instructions.Operations.POP_FLAGS w)) := by
  have legacy := op.legacy.1.1.2.1
  have prefixRun (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder false ip c).run (afterFetches z n) =
        some ((Decode_Legacy_0_Opcode_9D ip c).run (afterFetches z j)) :=
    decodeLegacy0_run_of_opcode9D _ _ _ _ legacy (op.read z v) (d.mode.after v j)
  cases osz : c.osz_prefix_present with
  | false =>
    refine ⟨64,.inr rfl,?_⟩
    intro z v
    rw [prefixRun z v,decodeLegacy0Opcode9D_run_of_popfq _ _ _ osz (d.mode.after v j)
      (features d.hardware.machine.env _)]
    exact congrArg some (checkPop _ _ _ (Instructions.Operations.POP_FLAGS 64))
  | true =>
    have bit : c.rex_w = 0 ∨ c.rex_w = 1 := (show ∀ b : BitVec 1, b = 0 ∨ b = 1 by decide) _
    rcases bit with rex|rex
    · refine ⟨16,.inl rfl,?_⟩
      intro z v
      rw [prefixRun z v,decodeLegacy0Opcode9D_run_of_popf _ _ _ osz rex (d.mode.after v j)
        (features d.hardware.machine.env _)]
      exact congrArg some (checkPop _ _ _ (Instructions.Operations.POP_FLAGS 16))
    · refine ⟨64,.inr rfl,?_⟩
      intro z v
      rw [prefixRun z v,wideDecoder ip osz rex (d.mode.after v j)
        (features d.hardware.machine.env _)]
      exact congrArg some (checkPop _ _ _ (Instructions.Operations.POP_FLAGS 64))

end FlagStack

theorem Opcode.popFlags (op : Opcode i s false c ip 0x9d n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  obtain ⟨w,width,decode⟩ := FlagStack.decode op d
  cases lock : c.lock_prefix_present with
  | true =>
    refine op.locked d j ?_
    intro z v
    rw [decode z v,FlagStack.result,lock]
    rfl
  | false =>
    let a := BitVec.add ip 1#64
    have h := ((d.stackReady extra).after j).next a
    have step (z : BusCpu) (v : Prefix.Variant i s z) :
        (decoder false ip c).run (afterFetches z n) =
          some ((Instructions.Operations.POP_FLAGS w).run {afterFetches z j with Next_IP := a}) := by
      rw [decode z v,FlagStack.result,lock]
      rfl
    rcases FlagStack.popRun h d.ready.fields.iopl width with ⟨e,err,fail⟩|⟨f,safe,run⟩
    · let fx : MemEffect := ⟨(afterFetches (afterFetches s j) 1).oracle,[],[]⟩
      refine (op.memoryFault d (Regs.linear s a s.RFLAGS) (.refl _) fx
        (by intro p hp; cases hp) err ?_).path
      intro z v
      rw [step z v,fail _ (variantNext (variantAfter v j) a)]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · let fx : MemEffect := ⟨(dataAccess (afterFetches s j) "load").oracle,["load"],[]⟩
      let u : Regs := {Regs.linear s a f with regs :=
        ((Operand.reg 4 : Operand 64).write s (stackPtr s + BitVec.ofNat 64 (w/8))).GPR}
      refine (op.memory d u safe fx (by intro p hp; cases hp)
        (.straight rfl (Canonical.next (op.low d) (k := 1) (by decide))) ?_).path
      intro z v
      rw [step z v,run _ (variantNext (variantAfter v j) a)]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl

def flagStackPrimary : List (BitVec 8) := [0x9c,0x9d]

theorem Opcode.flagStack (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (member : x ∈ flagStackPrimary) :
    PathReplay i s := by
  simp only [flagStackPrimary,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact (op.pushFlags d extra).path
  · exact op.popFlags d extra

end Kernel.Proofs.Direct.UserInstr
