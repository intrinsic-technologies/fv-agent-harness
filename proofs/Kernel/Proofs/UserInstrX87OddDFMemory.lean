import Kernel.Proofs.UserInstrX87OddDBMemory
import Kernel.Proofs.UserInstrX87OddToInt
import X86Proofs.Step.Decode.Legacy0OpcodeDF

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem Uniform.toInt (x : BitVec 80) (rc : Runtime.Bits 2) (w : Int)
    (hw : w = 16 ∨ w = 32 ∨ w = 64) :
    Uniform (liftM (FP87.Convert_To_Integer x rc w true) : Action _) := by
  obtain ⟨v,hv,_⟩ := ToInt.integerTotal x rc w hw
  exact Uniform.lift hv

theorem Uniform.fistAt (x : BitVec 80) (w : Int) (hw : w = 16 ∨ w = 64) :
    Uniform (Instructions.Operations.FIST x w) := by
  rcases hw with rfl | rfl
  all_goals
    unfold Instructions.Operations.FIST
    repeat' first
    | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
    | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
    | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact Uniform.pure _
    | with_reducible exact Uniform.empty 0 (by decide)
    | with_reducible exact Uniform.unmasked _
    | with_reducible exact Uniform.assertOk (by decide)
    | with_reducible exact Uniform.zeroOk (by decide)
    | with_reducible exact Uniform.read (fun s => fp87ControlRC_run s) (fun _ _ => rfl)
    | exact Uniform.toInt _ _ _ (by decide)
    | with_reducible exact Uniform.lift (bit_eq _)
    | exact Uniform.readOf _ (by decide)

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "df_select" lemma:ident : tactic => `(tactic| (
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeDF _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact congrArg some ($lemma _ _ ip c b md reg (d.mode.after v k)
    (features d.hardware.machine.env _) (read z v))))

set_option hygiene false in
local macro "x87_tail" : tactic => `(tactic| (
  unfold FP87_Status.setSF FP87_Status.setC0 FP87_Status.setC1 FP87_Status.setC2
    FP87_Status.setC3
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | exact Uniform.info env _ _ true seg off (fun _ => ⟨a,hseg.toSegAccess⟩)))

set_option hygiene false in
local macro "fild_tail" width:num conv:ident : tactic => `(tactic| (
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  rcases sel.task d with done | sel
  · exact done
  rcases sel.waiting d with done | sel
  · exact done
  obtain ⟨a,hseg⟩ := hs off
  refine Stage.read (N := $width) d (Stage.start sel) (Good.start i s l) hseg
    (by unfold UserAccess.Width; omega) (.inl rfl) ?_
  intro v stage
  refine Stage.sets d stage (Good.start i s l).load ?_ can
  exact (Uniform.lift ($conv v)).thenSets (fun src =>
    (Sets.next next).thenUniform (fun _ => Uniform.pushResult (Uniform.fld src 0 true)
      (Uniform.info env 0xdf _ true seg off (fun _ => ⟨a,hseg.toSegAccess⟩))))))

set_option hygiene false in
local macro "fist_tail" width:num : tactic => `(tactic| (
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  rcases sel.task d with done | sel
  · exact done
  rcases sel.waiting d with done | sel
  · exact done
  obtain ⟨a,hseg⟩ := hs off
  refine Stage.uniform d (Stage.start sel) (Good.start i s l) (Uniform.readSTi 0 (by decide)) ?_
  intro src t1 g1 _ stage
  have stage := Stage.next stage
  refine Stage.writable (N := $width) d stage (g1.next next) hseg
    (by unfold UserAccess.Width; omega) ?_
  intro stage
  refine Stage.uniform d stage ⟨g1.safe,g1.mx,g1.confined⟩
    (Uniform.fistAt src $width (by decide)) ?_
  rintro ⟨result,wr,status⟩ t2 g2 nx2 stage
  have nx : t2.Next_IP = next := nx2
  cases wr
  · refine Stage.finish d stage g2 ?_ (by show Canonical t2.Next_IP; rw [nx]; exact can)
    simp only [↓reduceIte,Bool.false_eq_true]
    x87_tail
  · refine Stage.write (N := $width) d stage g2 hseg (by unfold UserAccess.Width; omega) ?_
    intro ops g3 stage
    refine Stage.finish d stage g3 ?_ (by show Canonical t2.Next_IP; rw [nx]; exact can)
    x87_tail))

theorem dfFild16 (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 0#3) : PathReplay i s := by
  have env := d.hardware.machine.env
  have sel : Selected op k (Instructions.FILD_ST0_MEMmem16int (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDF) := by
    df_select decodeLegacy0OpcodeDF_run_of_r0_memory
  unfold Instructions.FILD_ST0_MEMmem16int at sel
  fild_tail 16 fp87ConvertFromInteger_eq16

theorem dfFild64 (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 5#3) : PathReplay i s := by
  have env := d.hardware.machine.env
  have sel : Selected op k (Instructions.FILD_ST0_MEMm64int (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDF) := by
    df_select decodeLegacy0OpcodeDF_run_of_r5_memory
  unfold Instructions.FILD_ST0_MEMm64int at sel
  fild_tail 64 fp87ConvertFromInteger_eq64

theorem dfFist16 (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 2#3 ∨ b.extractLsb' 3 3 = 3#3) :
    PathReplay i s := by
  have env := d.hardware.machine.env
  rcases reg with reg | reg
  · have sel : Selected op k (Instructions.FIST_MEMmem16int_ST0 (BitVec.add ip 2#64) c
        (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDF) := by
      df_select decodeLegacy0OpcodeDF_run_of_r2_memory
    unfold Instructions.FIST_MEMmem16int_ST0 at sel
    fist_tail 16
  · have sel : Selected op k (Instructions.FISTP_MEMmem16int_ST0 (BitVec.add ip 2#64) c
        (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDF) := by
      df_select decodeLegacy0OpcodeDF_run_of_r3_memory
    unfold Instructions.FISTP_MEMmem16int_ST0 at sel
    fist_tail 16

theorem dfFistp64 (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 7#3) : PathReplay i s := by
  have env := d.hardware.machine.env
  have sel : Selected op k (Instructions.FISTP_MEMm64int_ST0 (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDF) := by
    df_select decodeLegacy0OpcodeDF_run_of_r7_memory
  unfold Instructions.FISTP_MEMm64int_ST0 at sel
  fist_tail 64

end Kernel.Proofs.Direct.UserInstr.X87Odd
