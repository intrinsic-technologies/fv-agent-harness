import Kernel.Proofs.UserInstrX87OddCatch
import Kernel.Proofs.UserInstrX87OddD9Env

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem Uniform.toFloat32 (x : BitVec 80) : Uniform (FP87.Convert_To_Float x 32 : Action _) := by
  unfold FP87.Convert_To_Float FP87_Control.OM FP87_Control.UM FP87.Is_Round_Up
  repeat' first
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.assertOk (by decide)
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.masks
  | with_reducible exact Uniform.lift (classify_eq _)
  | with_reducible exact Uniform.read (fun s => fp87ControlRC_run s) (fun _ _ => rfl)
  | with_reducible exact Uniform.lift (stdIsZero_eq_ok _ (by decide))
  | with_reducible exact Uniform.lift (bit_eq _)
  | with_reducible exact Uniform.reqLow _ (by decide) (by decide) (by decide) (by decide)
  | with_reducible exact Uniform.reqIncl _ (by decide) (by decide) (by decide)
  | with_reducible exact Uniform.roundMode
  | with_reducible exact Uniform.allOnesOk (by decide)
  | with_reducible exact Uniform.reqLowInt _ (by decide) (by decide)
  | with_reducible exact Uniform.unmaskedExc _ _
  | with_reducible exact Uniform.allOnesTest _ (by decide)
  | (with_reducible refine Uniform.srl64 _ _ ?_); intro
    (try simp only [decide_eq_true_eq,unsigned_eq] at *); omega
  | (with_reducible refine Uniform.reqLow _ ?_ ?_ ?_ ?_) <;>
    ((try simp only [decide_eq_true_eq,unsigned_eq] at *); omega)
  | (with_reducible refine Uniform.reqIncl _ ?_ ?_ ?_) <;>
    ((try simp only [decide_eq_true_eq,unsigned_eq] at *); omega)
  | (with_reducible refine Uniform.lift (stdIsZero_eq_ok _ ?_)) <;>
    ((try simp only [decide_eq_true_eq,unsigned_eq] at *); omega)
  | dsimp only
  | split

theorem Uniform.fstConvert32 (x : BitVec 80) :
    Uniform (Instructions.Operations.FST_Convert x 32) := by
  unfold Instructions.Operations.FST_Convert FP87_Control.OM FP87_Control.UM
  repeat' first
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.assertOk (by decide)
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.masks
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.toFloat32 _
  | with_reducible exact Uniform.unmaskedExc _ _
  | with_reducible exact Uniform.lift (bit_eq _)
  | exact Uniform.readOf _ (by decide)
  | dsimp only
  | split

theorem Uniform.fldcw (src : BitVec 16) : Uniform (Instructions.Operations.FLDCW src) := by
  unfold Instructions.Operations.FLDCW FP87_Control.setRESERVED_ONE FP87_Control.setRESERVED_ZERO
    FP87_Status.setC0 FP87_Status.setC1 FP87_Status.setC2 FP87_Status.setC3
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.flags
  | with_reducible exact Uniform.process _
  | exact Uniform.modify _ (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Total.fnstcw : Total Instructions.Operations.FNSTCW := by
  unfold Instructions.Operations.FNSTCW FP87_Status.setC0 FP87_Status.setC1 FP87_Status.setC2
    FP87_Status.setC3
  repeat' first
  | (with_reducible refine Total.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Total.bind ?_ (fun _ => ?_)
  | with_reducible exact Total.pure _
  | with_reducible exact Total.fswBit _ _
  | with_reducible exact Total.unspecified 1 (by decide)

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "d9_select" lemma:ident : tactic => `(tactic| (
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeD9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact $lemma _ _ ip c b md reg (d.mode.after v k) (features d.hardware.machine.env _) (read z v)))

set_option hygiene false in
local macro "x87_mem_tail" : tactic => `(tactic| (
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

theorem d9Fld32 (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 0#3) : PathReplay i s := by
  have env := d.hardware.machine.env
  have sel : Selected op k (Instructions.FLD_ST0_MEMmem32real (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xD9) := by
    d9_select decodeLegacy0OpcodeD9_run_of_r0_memory
  unfold Instructions.FLD_ST0_MEMmem32real at sel
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  rcases sel.task d with done | sel
  · exact done
  rcases sel.waiting d with done | sel
  · exact done
  obtain ⟨a,hseg⟩ := hs off
  refine Stage.read (N := 32) d (Stage.start sel) (Good.start i s l) hseg
    (by unfold UserAccess.Width; omega) (.inl rfl) ?_
  intro v stage
  refine Stage.sets d stage (Good.start i s l).load ?_ can
  refine (Uniform.lift (fp87ConvertFromFloat_eq32 v)).thenSets ?_
  rintro ⟨src,den⟩
  exact (Sets.next next).thenUniform (fun _ => Uniform.pushResult (Uniform.fldConvert src den)
    (Uniform.info env 0xd9 _ true seg off (fun _ => ⟨a,hseg.toSegAccess⟩)))

theorem d9FstAny (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 2#3 ∨ b.extractLsb' 3 3 = 3#3) :
    PathReplay i s := by
  have env := d.hardware.machine.env
  rcases reg with reg | reg
  all_goals
    first
    | have sel : Selected op k (Instructions.FST_MEMmem32real_ST0 (BitVec.add ip 2#64) c
          (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xD9) := by
        d9_select decodeLegacy0OpcodeD9_run_of_r2_memory
      unfold Instructions.FST_MEMmem32real_ST0 at sel
    | have sel : Selected op k (Instructions.FSTP_MEMmem32real_ST0 (BitVec.add ip 2#64) c
          (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xD9) := by
        d9_select decodeLegacy0OpcodeD9_run_of_r3_memory
      unfold Instructions.FSTP_MEMmem32real_ST0 at sel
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
    refine Stage.writable (N := 32) d stage (g1.next next) hseg (by unfold UserAccess.Width; omega) ?_
    intro stage
    refine Stage.uniform d stage ⟨g1.safe,g1.mx,g1.confined⟩ (Uniform.fstConvert32 src) ?_
    rintro ⟨result,wr,status⟩ t2 g2 nx2 stage
    have nx : t2.Next_IP = next := nx2
    cases wr
    · refine Stage.finish d stage g2 ?_ (by show Canonical t2.Next_IP; rw [nx]; exact can)
      simp only [↓reduceIte,Bool.false_eq_true]
      x87_mem_tail
    · refine Stage.write (N := 32) d stage g2 hseg (by unfold UserAccess.Width; omega) ?_
      intro ops g3 stage
      refine Stage.finish d stage g3 ?_ (by show Canonical t2.Next_IP; rw [nx]; exact can)
      x87_mem_tail

theorem d9Fldcw (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 5#3) : PathReplay i s := by
  have sel : Selected op k (Instructions.FLDCW_MEMmem16 (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 0 3)) := by
    d9_select decodeLegacy0OpcodeD9_run_of_r5_memory
  unfold Instructions.FLDCW_MEMmem16 at sel
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  rcases sel.task d with done | sel
  · exact done
  rcases sel.waiting d with done | sel
  · exact done
  obtain ⟨a,hseg⟩ := hs off
  refine Stage.read (N := 16) d (Stage.start sel) (Good.start i s l) hseg
    (by unfold UserAccess.Width; omega) (.inl rfl) ?_
  intro v stage
  exact Stage.sets d stage (Good.start i s l).load
    ((Sets.next next).thenUniform (fun _ => Uniform.fldcw v)) can

theorem d9Fnstcw (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 7#3) : PathReplay i s := by
  have sel : Selected op k (Instructions.FNSTCW_MEMmem16 (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 0 3)) := by
    d9_select decodeLegacy0OpcodeD9_run_of_r7_memory
  unfold Instructions.FNSTCW_MEMmem16 at sel
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  rcases sel.task d with done | sel
  · exact done
  obtain ⟨a,hseg⟩ := hs off
  have stage := Stage.getStatus (Stage.start sel) (fun X Y h => by dsimp only; rw [h])
  refine Stage.tryStore (sv := (afterFetches s l).FP87_Status) d stage (Good.start i s l)
    Total.fnstcw hseg can ?_
  intro err Y fault
  obtain ⟨info,rfl,vec⟩ := fault
  dsimp only
  rcases vec with h|h|h|h <;>
    (simp only [h,beq_self_eq_true,Bool.true_or,Bool.or_true,pure_bind,↓reduceIte]; rfl)

end Kernel.Proofs.Direct.UserInstr.X87Odd
