import Kernel.Proofs.UserInstrX87OddDFMemory
import Kernel.Proofs.UserInstrX87OddRestore

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem Uniform.forIn {γ β : Type} (l : List γ) {f : γ → β → Action (ForInStep β)}
    (hf : ∀ a, a ∈ l → ∀ b, Uniform (f a b)) : ∀ b, Uniform (forIn l b f) := by
  induction l with
  | nil =>
    intro b
    rw [List.forIn_nil]
    exact Uniform.pure b
  | cons a as ih =>
    intro b
    rw [List.forIn_cons]
    refine (hf a List.mem_cons_self b).bind ?_
    intro r
    cases r with
    | done b' => exact Uniform.pure b'
    | yield b' => exact ih (fun a' h => hf a' (List.mem_cons_of_mem _ h)) b'

theorem Uniform.tdiv (a : Int) : Uniform (Std.Integer.Truncated_Divide a 10 : Action Int) :=
  Uniform.value (v := Int.tdiv a 10) (fun _ => by
    unfold Std.Integer.Truncated_Divide Runtime.truncatedDivide
    rw [assert_of_true (by decide)]
    rfl)

theorem Uniform.tmod (a : Int) : Uniform (Std.Integer.Truncated_Remainder a 10 : Action Int) :=
  Uniform.value (v := Int.tmod a 10) (fun _ => by
    unfold Std.Integer.Truncated_Remainder Runtime.truncatedRemainder
    rw [assert_of_true (by decide)]
    rfl)

theorem Uniform.fbld (src : BitVec 80) : Uniform (Instructions.Operations.FBLD src) := by
  unfold Instructions.Operations.FBLD FP87.Convert_From_BCD Emulate_FBLD
  repeat' first
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | (with_reducible refine Uniform.forIn _ (fun _ _ _ => ?_) _)
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.unspecified _ (by decide)
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.empty 7 (by decide)
  | with_reducible exact Uniform.indefinite
  | exact Uniform.lift (fp87ConvertFromInteger_eq64 _)
  | dsimp only
  | split

theorem Uniform.emulateFbstp (x : BitVec 80)
    (h : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal) :
    Uniform (Emulate_FBSTP x : Action _) := by
  have hc : ((fp87Class x == .FP87_Class_Normal) || (fp87Class x == .FP87_Class_Denormal)) = true := by
    rcases h with h | h <;> rw [h] <;> decide
  unfold Emulate_FBSTP FP87_Control.RC
  simp only [classify_eq,liftM_ok,pure_bind,hc]
  repeat' first
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | (with_reducible refine Uniform.forIn _ (fun _ _ _ => ?_) _)
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.assertOk rfl
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.read (fun s => fp87ControlRC_run s) (fun _ _ => rfl)
  | with_reducible exact Uniform.tdiv _
  | with_reducible exact Uniform.tmod _
  | exact Uniform.toInt _ _ 64 (by decide)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split

theorem Uniform.toBcd (x : BitVec 80) : Uniform (FP87.Convert_F80_To_BCD x : Action _) := by
  unfold FP87.Convert_F80_To_BCD
  simp only [classify_eq,liftM_ok,pure_bind]
  cases h : fp87Class x
  all_goals
    dsimp only
    repeat' first
    | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
    | with_reducible exact Uniform.pure _
    | with_reducible exact Uniform.zeroOk (by decide)
    | with_reducible exact Uniform.indefinite
    | with_reducible exact Uniform.readOf _ (by decide)
    | exact Uniform.emulateFbstp x (by simp [h])
    | exact Uniform.liftOk ⟨_,rfl⟩
    | dsimp only
    | split

theorem Uniform.fbstp (src : BitVec 80) : Uniform (Instructions.Operations.FBSTP src) := by
  unfold Instructions.Operations.FBSTP
  repeat' first
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.toBcd _
  | with_reducible exact Uniform.readOf _ (by decide)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split

theorem df_bcd_select (c : Instruction_Context) (b : BitVec 8) (md : b.extractLsb' 6 2 ≠ 3#2)
    {k : Int} (hk : (b.extractLsb' 3 3 = 4#3 ∧ k = 1) ∨ (b.extractLsb' 3 3 = 6#3 ∧ k = 2)) :
    Select_Legacy_0_Opcode_DF c true b = .ok k := by
  rcases hk with ⟨reg,rfl⟩ | ⟨reg,rfl⟩ <;>
    simp [Select_Legacy_0_Opcode_DF,x86_runtime,pure,Except.pure,md,reg,HAnd.hAnd,AndOp.and,
      strictAnd]

variable [inst : Bindings]

theorem df_fbld (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 4#3)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DF ip c 0xdf).run s =
      (Instructions.FBLD_ST0_MEMmem80dec (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDF).run t := by
  have sel := df_bcd_select c b md (.inl ⟨reg,rfl⟩)
  unfold Decode_Legacy_0_Opcode_DF
  decode_modrm_form s t ip read mode feat sel

theorem df_fbstp (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DF ip c 0xdf).run s =
      (Instructions.FBSTP_MEMmem80dec_ST0 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDF).run t := by
  have sel := df_bcd_select c b md (.inr ⟨reg,rfl⟩)
  unfold Decode_Legacy_0_Opcode_DF
  decode_modrm_form s t ip read mode feat sel

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "df_select" lemma:ident : tactic => `(tactic| (
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeDF _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact congrArg some ($lemma _ _ ip c b md reg (d.mode.after v k)
    (features d.hardware.machine.env _) (read z v))))

set_option hygiene false in
local macro "bcd_tail" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.push
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | with_reducible exact Uniform.fbld _
  | exact Uniform.info env _ _ true seg off (fun _ => ⟨a,hseg.toSegAccess⟩)
  | dsimp only
  | split))

theorem dfFbld (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 4#3) : PathReplay i s := by
  have env := d.hardware.machine.env
  have sel : Selected op k (Instructions.FBLD_ST0_MEMmem80dec (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDF) := by
    df_select df_fbld
  unfold Instructions.FBLD_ST0_MEMmem80dec at sel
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
  refine (Sets.next next).thenUniform (fun _ => ?_)
  bcd_tail

theorem dfFbstp (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3) : PathReplay i s := by
  have env := d.hardware.machine.env
  have sel : Selected op k (Instructions.FBSTP_MEMmem80dec_ST0 (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDF) := by
    df_select df_fbstp
  unfold Instructions.FBSTP_MEMmem80dec_ST0 at sel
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
  refine Stage.uniform d stage (g1.next next) (Uniform.fbstp src) ?_
  rintro ⟨result,status⟩ t2 g2 nx2 stage
  have nx : t2.Next_IP = next := nx2
  refine Stage.uniform d stage g2 (Uniform.unmasked _) ?_
  intro u t3 g3 nx3 stage
  have nx' : t3.Next_IP = next := nx3.trans nx
  cases u
  · simp only [Bool.not_false,↓reduceIte] at stage
    have stage := Stage.step stage (BitVec.add off 8#64) (fun _ => rfl)
    refine Stage.writable (N := 16) d stage g3 hseg8 (by unfold UserAccess.Width; omega) ?_
    intro stage
    refine Stage.write (N := 64) d stage ⟨g3.safe,g3.mx,g3.confined⟩ hseg
      (by unfold UserAccess.Width; omega) ?_
    intro ops g4 stage
    have stage := Stage.step stage (BitVec.add off 8#64) (fun _ => rfl)
    refine Stage.write (N := 16) d stage g4 hseg8 (by unfold UserAccess.Width; omega) ?_
    intro ops' g5 stage
    refine Stage.finish d stage g5 ?_ (by show Canonical t3.Next_IP; rw [nx']; exact can)
    bcd_tail
  · refine Stage.finish d stage g3 ?_ (by show Canonical t3.Next_IP; rw [nx']; exact can)
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    bcd_tail

end Kernel.Proofs.Direct.UserInstr.X87Odd
