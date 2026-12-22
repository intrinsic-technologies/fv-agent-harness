import Kernel.Proofs.UserInstrX87OddSave
import Kernel.Proofs.UserInstrX87OddDDRestore
import X86Proofs.Step.Decode.Legacy0OpcodeD9

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {op : Opcode i s esc c ip x n j keep}

set_option hygiene false in
local macro "env_loop" : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Run.mode d ?_
  | with_reducible refine Run.itePos (by decide) ?_
  | with_reducible refine Run.iteNeg (by decide) ?_
  | (with_reducible refine Run.getThen (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Run.bind ?_ (fun _ => ?_)
  | with_reducible refine Run.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Run.pure _
  | with_reducible exact Run.readableAt d (hs _).choose_spec (by decide) (by unfold UserAccess.Width; decide)
  | with_reducible exact Run.readAt d (hs _).choose_spec (by decide) (by unfold UserAccess.Width; decide) (.inl rfl)
  | with_reducible exact Run.writableAt d (hs _).choose_spec (by decide) (by unfold UserAccess.Width; decide)
  | with_reducible exact Run.writeAt d (hs _).choose_spec (by decide) (by unfold UserAccess.Width; decide)
  | with_reducible exact Run.uniform d (Uniform.assertOk (by decide))
  | with_reducible exact Run.uniform d (Uniform.zeroOk (by decide))
  | with_reducible exact Run.uniform d (Uniform.allOnesOk (by decide))
  | with_reducible exact Run.uniform d (Uniform.zextOk _ (by decide))
  | with_reducible exact Run.uniform d (Uniform.unmaskedExc _ _)
  | with_reducible exact Run.uniform d (Uniform.readOf _ (by decide))
  | with_reducible exact Run.uniform d (Uniform.readWritten _)
  | with_reducible exact Run.uniform d (Uniform.unspecified 1 (by decide))
  | with_reducible exact Run.uniform d (Uniform.fcsDeprecation d.hardware.machine.env)
  | with_reducible exact Run.uniform d Uniform.ignoreConfig
  | with_reducible exact Run.uniform d (Uniform.liftOk ⟨_,rfl⟩)
  | ((with_reducible refine Run.uniform d (Uniform.modify _ ?_ ?_)) <;> intros <;> (first | rfl | exact ⟨rfl,rfl,.refl _,id⟩))
  | with_reducible exact Run.uniform d (Uniform.read (fun s => FxState.pack_run s) (fun _ _ => rfl))
  | with_reducible exact Run.uniform d (Uniform.read (fun s => FxState.expand_run s _) (fun _ _ => rfl))
  | dsimp only
  | split))

theorem Run.fldenv (d : DecoderState inst i s) (osz asz : Int) (ho : osz = 16 ∨ osz = 32 ∨ osz = 64)
    (ha : asz = 32 ∨ asz = 64) (seg : Segment) (ea : Addr)
    (hs : ∀ q, ∃ p, UserAccess.SegmentOK seg q p) :
    Run op (Instructions.Operations.FLDENV osz asz seg ea) := by
  rcases ho with rfl|rfl|rfl <;> rcases ha with rfl|rfl <;>
    unfold Instructions.Operations.FLDENV FP87.Load_Environment <;>
    env_loop

theorem Run.fnstenv (d : DecoderState inst i s) (osz asz : Int) (ho : osz = 16 ∨ osz = 32 ∨ osz = 64)
    (ha : asz = 32 ∨ asz = 64) (seg : Segment) (ea : Addr)
    (hs : ∀ q, ∃ p, UserAccess.SegmentOK seg q p) :
    Run op (Instructions.Operations.FNSTENV osz asz seg ea) := by
  rcases ho with rfl|rfl|rfl <;> rcases ha with rfl|rfl <;>
    unfold Instructions.Operations.FNSTENV FP87.Store_Environment FP87_Tag_Word.assign
      FP87_Control.setException_Masks FP87_Status.setES FP87_Status.setB FP87_Status.setC0
      FP87_Status.setC1 FP87_Status.setC2 FP87_Status.setC3 <;>
    env_loop

omit inst in
theorem d9_env_select (c : Instruction_Context) (b : BitVec 8) (md : b.extractLsb' 6 2 ≠ 3#2)
    {k : Int}
    (hk : (b.extractLsb' 3 3 = 4#3 ∧ ((c.rex_w = 1#1 ∧ k = 38) ∨
        (c.rex_w = 0#1 ∧ c.osz_prefix_present = false ∧ k = 39) ∨
        (c.rex_w = 0#1 ∧ c.osz_prefix_present = true ∧ k = 37))) ∨
      (b.extractLsb' 3 3 = 6#3 ∧ ((c.rex_w = 1#1 ∧ k = 10) ∨
        (c.rex_w = 0#1 ∧ c.osz_prefix_present = false ∧ k = 11) ∨
        (c.rex_w = 0#1 ∧ c.osz_prefix_present = true ∧ k = 9)))) :
    Select_Legacy_0_Opcode_D9 c true b = .ok k := by
  rcases hk with ⟨reg,⟨w,rfl⟩ | ⟨w,o,rfl⟩ | ⟨w,o,rfl⟩⟩ | ⟨reg,⟨w,rfl⟩ | ⟨w,o,rfl⟩ | ⟨w,o,rfl⟩⟩
  all_goals
    first
    | simp [Select_Legacy_0_Opcode_D9,x86_runtime,pure,Except.pure,md,reg,w,o,HAnd.hAnd,
        AndOp.and,strictAnd]
    | simp [Select_Legacy_0_Opcode_D9,x86_runtime,pure,Except.pure,md,reg,w,HAnd.hAnd,AndOp.and,
        strictAnd]

set_option hygiene false in
local macro "d9_env_decode" : tactic => `(tactic| (
  unfold Decode_Legacy_0_Opcode_D9
  decode_modrm_form_partial s t ip read mode feat sel))

theorem d9_fldenv28_2 (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 4#3) (w : c.rex_w = 1#1)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_D9 ip c 0xd9).run s =
      some ((Instructions.FLDENV_MEMmem28_2 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)).run t) := by
  have sel := d9_env_select c b md (.inl ⟨reg,.inl ⟨w,rfl⟩⟩)
  d9_env_decode

theorem d9_fldenv28_3 (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 4#3) (w : c.rex_w = 0#1)
    (o : c.osz_prefix_present = false)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_D9 ip c 0xd9).run s =
      some ((Instructions.FLDENV_MEMmem28_3 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)).run t) := by
  have sel := d9_env_select c b md (.inl ⟨reg,.inr (.inl ⟨w,o,rfl⟩)⟩)
  d9_env_decode

theorem d9_fldenv14_2 (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 4#3) (w : c.rex_w = 0#1)
    (o : c.osz_prefix_present = true)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_D9 ip c 0xd9).run s =
      some ((Instructions.FLDENV_MEMmem14_2 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)).run t) := by
  have sel := d9_env_select c b md (.inl ⟨reg,.inr (.inr ⟨w,o,rfl⟩)⟩)
  d9_env_decode

theorem d9_fnstenv28_2 (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3) (w : c.rex_w = 1#1)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_D9 ip c 0xd9).run s =
      some ((Instructions.FNSTENV_MEMmem28_2 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)).run t) := by
  have sel := d9_env_select c b md (.inr ⟨reg,.inl ⟨w,rfl⟩⟩)
  d9_env_decode

theorem d9_fnstenv28_3 (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3) (w : c.rex_w = 0#1)
    (o : c.osz_prefix_present = false)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_D9 ip c 0xd9).run s =
      some ((Instructions.FNSTENV_MEMmem28_3 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)).run t) := by
  have sel := d9_env_select c b md (.inr ⟨reg,.inr (.inl ⟨w,o,rfl⟩)⟩)
  d9_env_decode

theorem d9_fnstenv14_2 (s t : BusCpu) (ip : Addr) (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3) (w : c.rex_w = 0#1)
    (o : c.osz_prefix_present = true)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_D9 ip c 0xd9).run s =
      some ((Instructions.FNSTENV_MEMmem14_2 (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 0 3)).run t) := by
  have sel := d9_env_select c b md (.inr ⟨reg,.inr (.inr ⟨w,o,rfl⟩)⟩)
  d9_env_decode

variable {k : Nat} {b : BitVec 8}

set_option hygiene false in
local macro "env_select" lemma:ident form:ident : tactic => `(tactic| (
  have sel : Selected op k ($form (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 0 3)) := by
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeD9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    first
    | exact $lemma _ _ ip c b md reg w o (d.mode.after v k) (features d.hardware.machine.env _) (read z v)
    | exact $lemma _ _ ip c b md reg w (d.mode.after v k) (features d.hardware.machine.env _) (read z v)
  unfold $form at sel))

theorem d9Fldenv (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 4#3) : PathReplay i s := by
  have bit : ∀ v : BitVec 1, v = 0#1 ∨ v = 1#1 := by decide
  rcases bit c.rex_w with w|w
  · cases o : c.osz_prefix_present
    · env_select d9_fldenv28_3 Instructions.FLDENV_MEMmem28_3
      rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
      · exact done
      have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
      repeat (have sel := Selected.skip sel (by first | (rw [w]; decide) | exact o))
      rcases sel.task d with done | sel
      · exact done
      rcases sel.waiting d with done | sel
      · exact done
      exact Run.finish d (Run.fldenv d 32 c.address_size (by decide) op.legacy.address
        seg off hs) (Stage.next (Stage.start sel)) ((Good.start i s l).next next) can
    · env_select d9_fldenv14_2 Instructions.FLDENV_MEMmem14_2
      rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
      · exact done
      have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
      repeat (have sel := Selected.skip sel (by first | (rw [w]; decide) | exact o))
      rcases sel.task d with done | sel
      · exact done
      rcases sel.waiting d with done | sel
      · exact done
      exact Run.finish d (Run.fldenv d 16 c.address_size (by decide) op.legacy.address
        seg off hs) (Stage.next (Stage.start sel)) ((Good.start i s l).next next) can
  · env_select d9_fldenv28_2 Instructions.FLDENV_MEMmem28_2
    rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
    · exact done
    have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
    repeat (have sel := Selected.skip sel (by first | (rw [w]; decide) | exact o))
    rcases sel.task d with done | sel
    · exact done
    rcases sel.waiting d with done | sel
    · exact done
    exact Run.finish d (Run.fldenv d 64 c.address_size (by decide) op.legacy.address
      seg off hs) (Stage.next (Stage.start sel)) ((Good.start i s l).next next) can

theorem d9Fnstenv (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 6#3) : PathReplay i s := by
  have bit : ∀ v : BitVec 1, v = 0#1 ∨ v = 1#1 := by decide
  rcases bit c.rex_w with w|w
  · cases o : c.osz_prefix_present
    · env_select d9_fnstenv28_3 Instructions.FNSTENV_MEMmem28_3
      rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
      · exact done
      have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
      repeat (have sel := Selected.skip sel (by first | (rw [w]; decide) | exact o))
      rcases sel.task d with done | sel
      · exact done
      exact Run.finish d (Run.fnstenv d 32 c.address_size (by decide) op.legacy.address
        seg off hs) (Stage.next (Stage.start sel)) ((Good.start i s l).next next) can
    · env_select d9_fnstenv14_2 Instructions.FNSTENV_MEMmem14_2
      rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
      · exact done
      have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
      repeat (have sel := Selected.skip sel (by first | (rw [w]; decide) | exact o))
      rcases sel.task d with done | sel
      · exact done
      exact Run.finish d (Run.fnstenv d 16 c.address_size (by decide) op.legacy.address
        seg off hs) (Stage.next (Stage.start sel)) ((Good.start i s l).next next) can
  · env_select d9_fnstenv28_2 Instructions.FNSTENV_MEMmem28_2
    rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
    · exact done
    have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
    repeat (have sel := Selected.skip sel (by first | (rw [w]; decide) | exact o))
    rcases sel.task d with done | sel
    · exact done
    exact Run.finish d (Run.fnstenv d 64 c.address_size (by decide) op.legacy.address
      seg off hs) (Stage.next (Stage.start sel)) ((Good.start i s l).next next) can

end Kernel.Proofs.Direct.UserInstr.X87Odd
