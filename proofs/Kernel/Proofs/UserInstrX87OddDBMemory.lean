import Kernel.Proofs.UserInstrX87OddReadable
import Kernel.Proofs.PrepPciSimdToInt
import X86Proofs.Core.X87Trans
import X86Proofs.Step.Decode.Legacy0OpcodeDB

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "db_select" lemma:ident : tactic => `(tactic| (
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeDB _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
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

omit inst in
theorem Uniform.assertOk {cond : Bool} (h : cond = true) :
    Uniform (Runtime.assert cond : Action Unit) :=
  Uniform.value (fun X => by rw [assert_of_true h]; rfl)

omit inst in
theorem Uniform.zeroOk {m : Int} (h : 0 ≤ m) : Uniform (Std.Bits.Zero m : Action (Runtime.Bits m)) :=
  Uniform.value (fun X => by rw [stdZero_eq_pure h]; rfl)

omit inst in
theorem Uniform.readOf {m : Int} (v : Runtime.Bits m) (h : 0 ≤ m) :
    Uniform ((Runtime.InitializedBits.ofValue v).read : Action (Runtime.Bits m)) :=
  Uniform.value (v := v) (fun X => by rw [read_ofValue v h]; rfl)

omit inst in
theorem Uniform.toInt32 (x : BitVec 80) (rc : Runtime.Bits 2) :
    Uniform (liftM (FP87.Convert_To_Integer x rc 32 true) : Action _) := by
  obtain ⟨v,hv,_⟩ := Fx.integer_total x rc 32 (.inl rfl)
  exact Uniform.lift hv

omit inst in
theorem Uniform.fist32 (x : BitVec 80) : Uniform (Instructions.Operations.FIST x 32) := by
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
  | exact Uniform.toInt32 _ _
  | with_reducible exact Uniform.lift (bit_eq _)
  | exact Uniform.readOf _ (by decide)

theorem dbFild (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdb n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 0#3) : PathReplay i s := by
  have env := d.hardware.machine.env
  have sel : Selected op k (Instructions.FILD_ST0_MEMmem32int (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDB) := by
    db_select decodeLegacy0OpcodeDB_run_of_r0_memory
  unfold Instructions.FILD_ST0_MEMmem32int at sel
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  rcases sel.task d with done | sel
  · exact done
  rcases sel.waiting d with done | sel
  · exact done
  obtain ⟨a,hseg⟩ := hs off
  refine Stage.read (N := 32) d (Stage.start sel) (Good.start i s l) hseg (by unfold UserAccess.Width; omega)
    (.inl rfl) ?_
  intro v stage
  refine Stage.sets d stage (Good.start i s l).load ?_ can
  exact (Uniform.lift (fp87ConvertFromInteger_eq32 v)).thenSets (fun src =>
    (Sets.next next).thenUniform (fun _ => Uniform.pushResult (Uniform.fld src 0 true)
      (Uniform.info env 0xdb _ true seg off (fun _ => ⟨a,hseg.toSegAccess⟩))))

theorem dbFstp80 (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdb n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 7#3) : PathReplay i s := by
  have env := d.hardware.machine.env
  have sel : Selected op k (Instructions.FSTP_MEMmem80real_ST0 (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDB) := by
    db_select decodeLegacy0OpcodeDB_run_of_r7_memory
  unfold Instructions.FSTP_MEMmem80real_ST0 at sel
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  rcases sel.task d with done | sel
  · exact done
  rcases sel.waiting d with done | sel
  · exact done
  obtain ⟨a,hseg⟩ := hs off
  obtain ⟨a8,hseg8⟩ := hs (BitVec.add off 8#64)
  refine Stage.uniform d (Stage.start sel) (Good.start i s l) (Uniform.readSTi 0 (by decide)) ?_
  intro src t1 g1 _ stage
  have stage := Stage.next stage
  refine Stage.uniform d stage (g1.next next) (Uniform.fst src) ?_
  rintro ⟨result,wr,status⟩ t2 g2 nx2 stage
  have nx : t2.Next_IP = next := nx2
  cases wr
  · refine Stage.finish d stage g2 ?_ (by show Canonical t2.Next_IP; rw [nx]; exact can)
    simp only [↓reduceIte,Bool.false_eq_true]
    x87_tail
  · have stage := Stage.step stage (BitVec.add off 8#64) (fun _ => rfl)
    refine Stage.writable (N := 16) d stage g2 hseg8 (by unfold UserAccess.Width; omega) ?_
    intro stage
    refine Stage.write (N := 64) d stage ⟨g2.safe,g2.mx,g2.confined⟩ hseg
      (by unfold UserAccess.Width; omega) ?_
    intro ops g3 stage
    have stage := Stage.step stage (BitVec.add off 8#64) (fun _ => rfl)
    refine Stage.write (N := 16) d stage g3 hseg8 (by unfold UserAccess.Width; omega) ?_
    intro ops' g4 stage
    refine Stage.finish d stage g4 ?_ (by show Canonical t2.Next_IP; rw [nx]; exact can)
    x87_tail

theorem dbFld80 (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdb n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 5#3) : PathReplay i s := by
  have env := d.hardware.machine.env
  have sel : Selected op k (Instructions.FLD_ST0_MEMmem80real (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDB) := by
    db_select decodeLegacy0OpcodeDB_run_of_r5_memory
  unfold Instructions.FLD_ST0_MEMmem80real at sel
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  rcases sel.task d with done | sel
  · exact done
  rcases sel.waiting d with done | sel
  · exact done
  obtain ⟨a,hseg⟩ := hs off
  obtain ⟨a8,hseg8⟩ := hs (BitVec.add off 8#64)
  have g0 := Good.start i s l
  refine Stage.readable (N := 80) d (Stage.start sel) g0 hseg
    (by unfold UserAccess.Width; omega) ?_
  intro stage
  refine Stage.read (N := 64) d stage ⟨g0.safe,g0.mx,g0.confined⟩ hseg
    (by unfold UserAccess.Width; omega) (.inl rfl) ?_
  intro lo stage
  have stage := Stage.step stage (BitVec.add off 8#64) (fun _ => rfl)
  refine Stage.read (N := 16) d stage ⟨g0.safe,g0.mx,g0.confined⟩ hseg8
    (by unfold UserAccess.Width; omega) (.inl rfl) ?_
  intro hi stage
  refine Stage.sets d stage ⟨g0.safe,g0.mx,g0.confined⟩ ?_ can
  exact (Sets.next next).thenUniform (fun _ => Uniform.pushResult (Uniform.fld _ 0 true)
    (Uniform.info env 0xdb _ true seg off (fun _ => ⟨a,hseg.toSegAccess⟩)))

theorem dbFistAny (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdb n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 2#3 ∨ b.extractLsb' 3 3 = 3#3) :
    PathReplay i s := by
  have env := d.hardware.machine.env
  rcases reg with reg | reg
  all_goals
    first
    | have sel : Selected op k (Instructions.FIST_MEMmem32int_ST0 (BitVec.add ip 2#64) c
          (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDB) := by
        db_select decodeLegacy0OpcodeDB_run_of_r2_memory
      unfold Instructions.FIST_MEMmem32int_ST0 at sel
    | have sel : Selected op k (Instructions.FISTP_MEMmem32int_ST0 (BitVec.add ip 2#64) c
          (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDB) := by
        db_select decodeLegacy0OpcodeDB_run_of_r3_memory
      unfold Instructions.FISTP_MEMmem32int_ST0 at sel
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
    refine Stage.uniform d stage ⟨g1.safe,g1.mx,g1.confined⟩ (Uniform.fist32 src) ?_
    rintro ⟨result,wr,status⟩ t2 g2 nx2 stage
    have nx : t2.Next_IP = next := nx2
    cases wr
    · refine Stage.finish d stage g2 ?_ (by show Canonical t2.Next_IP; rw [nx]; exact can)
      simp only [↓reduceIte,Bool.false_eq_true]
      x87_tail
    · refine Stage.write (N := 32) d stage g2 hseg (by unfold UserAccess.Width; omega) ?_
      intro ops g3 stage
      refine Stage.finish d stage g3 ?_ (by show Canonical t2.Next_IP; rw [nx]; exact can)
      x87_tail

end Kernel.Proofs.Direct.UserInstr.X87Odd
