import Kernel.Proofs.PrepNmiUserInstrDirect
import X86Proofs.Step.Decode.Legacy0OpcodeFF

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {x mr : BitVec 8} {n j k : Nat} {keep : Bool}

namespace Before

def same (b : Before) : MemEffect := ⟨b.oracle,b.events,[]⟩

def jump (b : Before) (s : BusCpu) (dest : Addr) : Regs :=
  ⟨s.RFLAGS,b.endIP,dest,true,s.GPR⟩

theorem sameCpu (b : Before) (v : Prefix.Variant i s z) :
    b.start z = (b.stay s).apply (b.same.apply z) := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem jumpCpu (b : Before) (v : Prefix.Variant i s z) (dest : Addr) :
    jumped (b.start z) dest = (b.jump s dest).apply (b.same.apply z) := by
  rw [b.sameCpu v]
  rfl

variable [inst : Bindings]

theorem replayJump (b : Before) (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (dest : Addr)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((X86.Instructions.Operations.JMP_NEAR 64 c dest true c.no_track_prefix).run (b.start z))) :
    PathReplay i s := by
  have check (z) (v : Prefix.Variant i s z) := checkVariant (b.access d) (b.variant v) dest
  have hw (z) (v : Prefix.Variant i s z) := variantHardware (b.access d).hardware (b.variant v)
  apply FullReplay.path
  cases valid : canonical48 dest
  · refine op.memoryFault d (b.stay s) (.refl _) b.same (fun _ h => by cases h) gpFault ?_
    intro z v
    have h := check z v
    rw [valid] at h
    have step := indirectJump (r := .error gp) (hw z v).machine (hw z v).cpl h c c.no_track_prefix
    exact (run z v).trans (congrArg some (step.trans (congrArg (Prod.mk _) (b.sameCpu v))))
  · have canon : Canonical dest := by unfold Canonical; rw [position,valid]
    refine op.memory d (b.jump s dest) (.refl _) b.same (fun _ h => by cases h) (.taken rfl canon) ?_
    intro z v
    have h := check z v
    rw [valid] at h
    have step := indirectJump (r := .ok ()) (hw z v).machine (hw z v).cpl h c c.no_track_prefix
    exact (run z v).trans (congrArg some (step.trans (congrArg (Prod.mk _) (b.jumpCpu v dest))))

def indirect (c : Instruction_Context) (isCall : Bool) (dest : Addr) : Prefix.SM Unit :=
  if isCall then call c dest false
  else X86.Instructions.Operations.JMP_NEAR 64 c dest true c.no_track_prefix

theorem replayIndirect (b : Before) (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (isCall : Bool) (dest : Addr)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((indirect c isCall dest).run (b.start z))) : PathReplay i s := by
  cases isCall
  · exact b.replayJump op d dest run
  · exact b.replayCall op d extra dest false run

end Before

variable [inst : Bindings]

def ModRM (i : Fin 16) (s : BusCpu) (ip : Addr) (j k : Nat) (mr : BitVec 8) : Prop :=
  ∀ z, Prefix.Variant i s z →
    (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches z j) = (.ok mr,afterFetches z k)

def regDest (s : BusCpu) (c : Instruction_Context) (mr : BitVec 8) : Addr :=
  s.GPR[gprIndex (gprNumber c.rex_b4 c.rex_b3 (mr.extractLsb' 0 3))]

def regOp (c : Instruction_Context) (ptr : Addr) (mr : BitVec 8)
    (isCall : Bool) : Prefix.SM Unit :=
  if isCall then X86.Instructions.CALL_NEAR_GPRv ptr c (mr.extractLsb' 0 3)
  else X86.Instructions.JMP_GPRv ptr c (mr.extractLsb' 0 3)

theorem selectReg (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    (byte : ModRM i s ip j k mr) (modEq : mr.extractLsb' 6 2 = 3)
    (isCall : Bool) (sel : mr.extractLsb' 3 3 = if isCall then 2 else 4)
    (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((regOp c (BitVec.add ip 2#64) mr isCall).run (afterFetches z k)) := by
  have md := d.mode.after v k
  have feat := features d.hardware.machine.env (afterFetches z k)
  refine (decodeLegacy0_run_of_opcodeFF _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
    (d.mode.after v j)).trans (congrArg some ?_)
  cases isCall
  · exact decodeLegacy0OpcodeFF_run_of_jmp_register _ _ _ _ _ modEq sel md feat (byte z v)
  · exact decodeLegacy0OpcodeFF_run_of_call_register _ _ _ _ _ modEq sel md feat (byte z v)

def indirectWidth (c : Instruction_Context) : Int :=
  if !c.is_mode64 then c.operand_size else 64

def indirectSized (c : Instruction_Context) (isCall : Bool) (w : Int)
    (x : BitVec w.toNat) : Prefix.SM Unit :=
  if isCall then X86.Instructions.Operations.CALL_NEAR w c x false true c.no_track_prefix
  else X86.Instructions.Operations.JMP_NEAR w c x true c.no_track_prefix

def regSized (c : Instruction_Context) (isCall : Bool) (ptr : Addr) (mr : BitVec 8)
    (w : Int) : Prefix.SM Unit := do
  let x ← Read_GPR (gprNumber c.rex_b4 c.rex_b3 (mr.extractLsb' 0 3)) w
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := ptr })
  indirectSized c isCall w x

theorem regOp_run (c : Instruction_Context) (ptr : Addr) (mr : BitVec 8) (isCall : Bool)
    (mode : c.is_mode64 = true) (md : In64BitMode z) :
    (regOp c ptr mr isCall).run z =
      if c.lock_prefix_present then (.error Prefix.ud,z)
      else (Before.indirect c isCall (regDest z c mr)).run (withNextIP z ptr) := by
  have eq : regOp c ptr mr isCall = regSized c isCall ptr mr (indirectWidth c) := by
    cases isCall <;> rfl
  have width : indirectWidth c = 64 := by simp [indirectWidth,mode]
  rw [eq,width]
  unfold regSized
  spec_bind_with (readGPR64_run z _ md)
  cases c.lock_prefix_present
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact nextStep z ptr (Before.indirect c isCall (regDest z c mr))
  · rfl

theorem registerTransfer (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (byte : ModRM i s ip j k mr) (modEq : mr.extractLsb' 6 2 = 3)
    (isCall : Bool) (sel : mr.extractLsb' 3 3 = if isCall then 2 else 4) :
    PathReplay i s := by
  have run (z) (v : Prefix.Variant i s z) := (selectReg op d byte modEq isCall sel v).trans
    (congrArg some (regOp_run c (BitVec.add ip 2#64) mr isCall op.legacy.1.1.1 (d.mode.after v k)))
  cases lock : c.lock_prefix_present
  · apply (Before.fetched s k (BitVec.add ip 2#64)).replayIndirect op d extra isCall (regDest s c mr)
    intro z v
    have eq := run z v
    have src : regDest (afterFetches z k) c mr = regDest s c mr := by
      unfold regDest
      rw [v.gpr]
    rw [lock,src,Before.fetch_start v] at eq
    exact eq
  · refine locked (k := k) op d ?_
    intro z v
    have eq := run z v
    rw [lock] at eq
    exact eq

end Kernel.Proofs.Direct.UserInstr.Branch
