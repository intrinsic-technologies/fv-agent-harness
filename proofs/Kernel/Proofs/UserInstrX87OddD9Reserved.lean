import Kernel.Proofs.UserInstrX87OddDFRegister
import X86Proofs.Step.Decode.Legacy0OpcodeD9

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

def d9Undefined (b : BitVec 8) : Prop :=
  (b.extractLsb' 6 2 ≠ 3#2 ∧ b.extractLsb' 3 3 = 1#3) ∨
  (b.extractLsb' 6 2 = 3#2 ∧
    ((b.extractLsb' 3 3 = 2#3 ∧ b.extractLsb' 0 3 ≠ 0#3) ∨
     (b.extractLsb' 3 3 = 4#3 ∧ (b.extractLsb' 0 3 = 2#3 ∨ b.extractLsb' 0 3 = 3#3 ∨
       b.extractLsb' 0 3 = 6#3 ∨ b.extractLsb' 0 3 = 7#3)) ∨
     (b.extractLsb' 3 3 = 5#3 ∧ b.extractLsb' 0 3 = 7#3)))

theorem d9Undefined.cases {b : BitVec 8} (bad : d9Undefined b) :
    (b.extractLsb' 6 2 ≠ 3#2 ∧ b.extractLsb' 3 3 = 1#3) ∨
    ∃ r m : BitVec 3, b.extractLsb' 6 2 = 3#2 ∧ b.extractLsb' 3 3 = r ∧ b.extractLsb' 0 3 = m ∧
      (r, m) ∈ ([(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(4,2),(4,3),(4,6),(4,7),(5,7)] :
        List (BitVec 3 × BitVec 3)) := by
  rcases bad with h | ⟨md,⟨reg,rm⟩ | ⟨reg,rm⟩ | ⟨reg,rm⟩⟩
  · exact .inl h
  · have r : ∀ v : BitVec 3, v ≠ 0#3 →
        v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by decide
    refine .inr ⟨_,_,md,reg,rfl,?_⟩
    rcases r _ rm with h|h|h|h|h|h|h <;> rw [h] <;> decide
  · refine .inr ⟨_,_,md,reg,rfl,?_⟩
    rcases rm with h|h|h|h <;> rw [h] <;> decide
  · exact .inr ⟨_,_,md,reg,rm,by decide⟩

theorem d9_zero (c : Instruction_Context) (b : BitVec 8) (bad : d9Undefined b) :
    Select_Legacy_0_Opcode_D9 c true b = .ok 0 := by
  rcases d9Undefined.cases bad with ⟨md,reg⟩ | ⟨r,m,md,reg,rm,hl⟩
  · simp [Select_Legacy_0_Opcode_D9,x86_runtime,pure,Except.pure,md,reg,HAnd.hAnd,AndOp.and,
      strictAnd]
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [Select_Legacy_0_Opcode_D9,x86_runtime,pure,Except.pure,md,reg,rm,HAnd.hAnd,
        AndOp.and,strictAnd]

variable [inst : Bindings]

theorem d9_undefined (s t : BusCpu) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (bad : d9Undefined b)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_D9 ip c 0xd9).run s = some (.error Prefix.ud,t) := by
  unfold Decode_Legacy_0_Opcode_D9
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ read).trans ?_
  decoder_select_partial t mode feat [] (d9_zero c b bad)
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  rcases d9Undefined.cases bad with ⟨md,reg⟩ | ⟨r,m,md,reg,rm,hl⟩
  · simp [x86_runtime,md,reg,HAnd.hAnd,AndOp.and,strictAnd]
    repeat' first
      | rfl
      | refine (partialSpecM_liftTotal_bind_run _ _ mode).trans ?_
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [x86_runtime,md,reg,rm,HAnd.hAnd,AndOp.and,strictAnd] <;>
      repeat' first
        | rfl
        | refine (partialSpecM_liftTotal_bind_run _ _ mode).trans ?_

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

theorem d9Reserved (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (bad : d9Undefined b) : PathReplay i s := by
  refine op.locked d k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeD9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact d9_undefined _ _ ip c b bad (d.mode.after v k) (features d.hardware.machine.env _) (read z v)

end Kernel.Proofs.Direct.UserInstr.X87Odd
