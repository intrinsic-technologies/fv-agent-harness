import Kernel.Proofs.PrepNmiUserInstrFFDecode
import Kernel.Proofs.PrepNmiUserInstrAccess
import Kernel.Proofs.PrepNmiUserInstrAdjust

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {k n j w : Nat} {keep : Bool} {mr : BitVec 8}

def Before.pair (s : BusCpu) (l : Nat) (endIP : Addr) : Before :=
  ⟨endIP,(dataAccess (dataAccess (afterFetches s l) "load") "load").oracle,["load","load"]⟩

theorem Before.pair_start (v : Prefix.Variant i s z) (l : Nat) (endIP : Addr) :
    withNextIP (dataAccess (dataAccess (afterFetches z l) "load") "load") endIP =
      (Before.pair s l endIP).start z := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem selectorFault (v : Prefix.Variant i s z) (l : Nat) :
    afterFetches (dataAccess (afterFetches z l) "load") 1 =
      (Regs.linear s s.Next_IP s.RFLAGS).apply
        (((Before.loaded s l s.Next_IP).fault 464).apply z) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

variable [inst : Bindings]

def farOp (isCall : Bool) (w : Int) (offset : BitVec w.toNat) (sel : Segment_Selector) :
    Prefix.SM Unit :=
  if isCall then X86.Instructions.Operations.CALL_FAR w offset sel
  else X86.Instructions.Operations.JMP_FAR w offset sel

def farSelector (isCall : Bool) (w : Int) (offset : BitVec w.toNat) : MemBody :=
    fun seg ea endIP => do
  let sel ← Logical_Mem_Read seg
    (← Std.Bits.Add_int (n := 64) ea (← Std.Integer.Positive_Divide w 8))
    16 .Memory_Read .Normal_Alignment false
  modify ({ · with Next_IP := endIP })
  farOp isCall w offset sel

def farOperand (isCall : Bool) (w : Int) : MemBody := fun seg ea endIP => do
  let offset ← Logical_Mem_Read seg ea w .Memory_Read .Normal_Alignment false
  farSelector isCall w offset seg ea endIP

theorem selectFar (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    (byte : ModRM i s ip j k mr) (md : mr.extractLsb' 6 2 ≠ 3)
    (isCall : Bool) (sel : mr.extractLsb' 3 3 = if isCall then 3 else 5)
    (size : c.operand_size = w) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((addressed c (BitVec.add ip 2#64) mr (readAt w (farSelector isCall w))).run
        (afterFetches z k)) := by
  refine (decodeLegacy0_run_of_opcodeFF _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
    (d.mode.after v j)).trans (congrArg some ?_)
  have h : (Decode_Legacy_0_Opcode_FF ip c).run (afterFetches z j) =
      (addressed c (BitVec.add ip 2#64) mr (farOperand isCall c.operand_size)).run
        (afterFetches z k) := by
    have eq := farDecode c md isCall sel (byte z v) (d.mode.after v k)
      (features d.hardware.machine.env _)
    cases isCall <;> exact eq
  rw [size] at h
  exact h

theorem farSelector_run (isCall : Bool) (offset : BitVec w) (seg : Segment) (ea endIP : Addr)
    {r : Result (BitVec 16)} {t : BusCpu}
    (read : (Logical_Mem_Read seg (ea + BitVec.ofNat 64 (w/8))
      16 .Memory_Read .Normal_Alignment false).run z = (r,t)) :
    (farSelector isCall w offset seg ea endIP).run z =
      match r with
      | .error e => (.error e,t)
      | .ok sel => (farOp isCall w offset sel).run (withNextIP t endIP) := by
  have add : Std.Bits.Add_int (n := 64) ea (↑(w/8 : Nat)) =
      .ok (ea + BitVec.ofNat 64 (w/8)) := by
    rw [stdAddInt_eq_ok _ _ (by decide),BitVec.ofInt_natCast]
    rfl
  unfold farSelector
  spec_bind_with (divide w z)
  spec_bind_with (liftM_run_of_ok add z)
  cases r with
  | error e => exact specM_bind_run_error _ _ read
  | ok sel =>
    refine (specM_bind_run _ _ read).trans ?_
    exact nextStep t endIP (farOp isCall w offset sel)

theorem farPointer (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (byte : ModRM i s ip j k mr) (md : mr.extractLsb' 6 2 ≠ 3)
    (isCall : Bool) (sel : mr.extractLsb' 3 3 = if isCall then 3 else 5)
    (cont : ∀ (b : Before) (w : Nat) (off : BitVec w) (cs : Segment_Selector),
      (w = 16 ∨ w = 32 ∨ w = 64) →
      (∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
        some ((farOp isCall w off cs).run (b.start z))) → PathReplay i s) : PathReplay i s := by
  obtain ⟨size,width,eq⟩ := generalWidth op.legacy
  have valid : Width size := by unfold Width; omega
  refine readReplay (k := k) op d extra md valid (farSelector isCall size)
    (fun _ v => selectFar op d byte md isCall sel eq v) ?_
  intro l off seg ea endIP which _ got
  obtain ⟨_,hs⟩ := extra.segment d op.legacy which (ea + BitVec.ofNat 64 (size/8))
  have acc := ((show AccessState inst i s from
    ⟨d.hardware,d.memory.holes,d.memory.slots i⟩).after l).load
  rcases UserAccess.read acc.hardware acc.holes acc.backed hs (n := 16)
      (by unfold Width; decide) .Normal_Alignment .Memory_Read (.inl rfl)
      false (by simp) (by simp) with ⟨e,err,fail⟩ | ⟨cs,ok⟩
  · apply FullReplay.path
    refine op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _)
      ((Before.loaded s l s.Next_IP).fault 464) (fun _ h => by cases h) err ?_
    intro z v
    have step := farSelector_run isCall off seg ea endIP (fail _ (variantLoad (variantAfter v l)))
    refine (got z v).trans (congrArg some (step.trans ?_))
    exact congrArg (Prod.mk _) (selectorFault v l)
  · refine cont (Before.pair s l endIP) size off cs width ?_
    intro z v
    refine (got z v).trans (congrArg some ?_)
    rw [← Before.pair_start v]
    exact farSelector_run isCall off seg ea endIP (ok _ (variantLoad (variantAfter v l)))

end Kernel.Proofs.Direct.UserInstr.Branch
