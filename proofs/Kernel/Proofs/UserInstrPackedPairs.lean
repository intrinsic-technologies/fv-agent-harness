import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrPackedPairsBinary
import Kernel.Proofs.UserInstrPackedPairsUnpack
import X86Proofs.Instructions.Punpckl.Operation
import X86Proofs.Instructions.Punpckh.Operation
import X86Proofs.Step.Decode.Legacy1Opcode6C
import X86Proofs.Step.Decode.Legacy1Opcode6D

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open Fx (Action Sets Uniform)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

def unpackLow (w : Nat) (hw : w = 8 ∨ w = 16 ∨ w = 32) : Unpack :=
  ⟨32,.inr (.inr (.inl rfl)),PUNPCKL_reg w,PUNPCKL_mem w,UNPCKL_lanes w 128,
    fun a b => ⟨_,punpckl_mmx_operation w hw a b⟩,
    fun a b => ⟨_,punpckl_mmx_mem_operation w hw a b⟩,
    fun a b => ⟨_,punpckl_operation w (by omega) a b⟩⟩

def unpackHigh (w : Nat) (hw : w = 8 ∨ w = 16 ∨ w = 32) : Unpack :=
  ⟨64,.inr (.inr (.inr (.inl rfl))),PUNPCKH_reg w,PUNPCKH_mem w,UNPCKH_lanes w 128,
    fun a b => ⟨_,punpckh_mmx_operation w hw a b⟩,
    fun a b => ⟨_,punpckh_mmx_mem_operation w hw a b⟩,
    fun a b => ⟨_,punpckh_operation w (by omega) a b⟩⟩

def quadLow : Binary :=
  ⟨PUNPCKL_reg 8,UNPCKL_lanes 64 128,
    fun a b => ⟨_,punpckl_mmx_operation 8 (by decide) a b⟩,
    fun a b => ⟨_,punpckl_operation 64 (by decide) a b⟩⟩

def quadHigh : Binary :=
  ⟨PUNPCKH_reg 8,UNPCKH_lanes 64 128,
    fun a b => ⟨_,punpckh_mmx_operation 8 (by decide) a b⟩,
    fun a b => ⟨_,punpckh_operation 64 (by decide) a b⟩⟩

variable [inst : Bindings]

theorem d60 : Dispatch 0x60 (unpackLow 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode60 s t ip c hr hm fetch

theorem d61 : Dispatch 0x61 (unpackLow 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode61 s t ip c hr hm fetch

theorem d62 : Dispatch 0x62 (unpackLow 32 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode62 s t ip c hr hm fetch

theorem d68 : Dispatch 0x68 (unpackHigh 8 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode68 s t ip c hr hm fetch

theorem d69 : Dispatch 0x69 (unpackHigh 16 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode69 s t ip c hr hm fetch

theorem d6A : Dispatch 0x6a (unpackHigh 32 (by decide)).decode :=
  fun s t ip c hr hm fetch => decodeLegacy1_run_of_opcode6A s t ip c hr hm fetch

theorem pairsUnpack {x : BitVec 8}
    (h : x ∈ ([0x60,0x61,0x62,0x68,0x69,0x6a] : List (BitVec 8))) :
    ∃ u : Unpack, Dispatch x u.decode := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,d60⟩
  · exact ⟨_,d61⟩
  · exact ⟨_,d62⟩
  · exact ⟨_,d68⟩
  · exact ⟨_,d69⟩
  · exact ⟨_,d6A⟩

omit inst in
theorem select6C_none (c : Instruction_Context) (hosz : c.osz_prefix_present = false)
    (b : BitVec 8) : Select_Legacy_1_Opcode_6C c true true b = .ok 0 := by
  simp [Select_Legacy_1_Opcode_6C,x86_runtime,pure,Except.pure,hosz,HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem select6D_none (c : Instruction_Context) (hosz : c.osz_prefix_present = false)
    (b : BitVec 8) : Select_Legacy_1_Opcode_6D c true true b = .ok 0 := by
  simp [Select_Legacy_1_Opcode_6D,x86_runtime,pure,Except.pure,hosz,HAnd.hAnd,AndOp.and,strictAnd]

abbrev Form := Addr → Instruction_Context → BitVec 2 → BitVec 3 → BitVec 3 → Action Unit

def quadForm (R M : Form) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Action Unit :=
  if c.osz_prefix_present then
    if b.extractLsb' 6 2 = 3#2 then
      R (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3)
    else M (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3)
  else liftM Report_Invalid_Opcode

theorem decode6C (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_6C ip c).run s =
      (quadForm Instructions.PUNPCKLQDQ_XMMdq_XMMq Instructions.PUNPCKLQDQ_XMMdq_MEMdq ip c b).run t := by
  have sse := Fx.sse2 env t
  unfold quadForm
  cases hosz : c.osz_prefix_present
  · unfold Decode_Legacy_1_Opcode_6C
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
    refine (specM_bind_run _ _ read).trans ?_
    decoder_select t m f [sse] (select6C_none c hosz b)
    try simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
    refine (specM_bind_run _ _ m).trans ?_
    rw [hosz]
    rfl
  · split
    · split
      · rename_i md
        exact decodeLegacy1Opcode6C_run_of_66_register s t ip c hosz b md m f sse read
      · rename_i md
        exact decodeLegacy1Opcode6C_run_of_66_memory s t ip c hosz b md m f sse read
    · rename_i bad
      exact absurd rfl bad

theorem decode6D (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t))
    (m : In64BitMode t) (f : DecoderFeatures t) :
    (Decode_Legacy_1_Opcode_6D ip c).run s =
      (quadForm Instructions.PUNPCKHQDQ_XMMdq_XMMq Instructions.PUNPCKHQDQ_XMMdq_MEMdq ip c b).run t := by
  have sse := Fx.sse2 env t
  unfold quadForm
  cases hosz : c.osz_prefix_present
  · unfold Decode_Legacy_1_Opcode_6D
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
    refine (specM_bind_run _ _ read).trans ?_
    decoder_select t m f [sse] (select6D_none c hosz b)
    try simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
    refine (specM_bind_run _ _ m).trans ?_
    rw [hosz]
    rfl
  · split
    · split
      · rename_i md
        exact decodeLegacy1Opcode6D_run_of_66_register s t ip c hosz b md m f sse read
      · rename_i md
        exact decodeLegacy1Opcode6D_run_of_66_memory s t ip c hosz b md m f sse read
    · rename_i bad
      exact absurd rfl bad

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context} {x : BitVec 8}
  {n j k : Nat} {keep : Bool}

omit inst in
theorem quadLowReg_sets (legacy : Prefix.Legacy s c) (a : Addr) (reg rm : BitVec 3) :
    Sets a (Instructions.PUNPCKLQDQ_XMMdq_XMMq a c 3 reg rm) := by
  unfold Instructions.PUNPCKLQDQ_XMMdq_XMMq
  refine (Uniform.readXMM _ 128 (by decide) (by decide)).thenSets (fun x => ?_)
  refine (Uniform.lift (calculateRM_run_of_mod3 rm c legacy.1.1.2.2.2.1)).thenSets (fun r => ?_)
  refine (Uniform.readXMM r 128 (by decide) (by decide)).thenSets (fun y => ?_)
  iterate 3 apply reject
  apply cr4
  apply cr0
  exact quadLow.xxFinish_sets legacy a reg x y

theorem quadLowMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (md : BitVec 2) (reg rm : BitVec 3) (hm : md ≠ 3) :
    FxMove.Selected op k (Instructions.PUNPCKLQDQ_XMMdq_MEMdq (BitVec.add ip 2#64) c md reg rm) := by
  unfold Instructions.PUNPCKLQDQ_XMMdq_MEMdq
  refine FxMove.Selected.address d hm (fun _ _ next _ _ l canon which => ?_)
  refine FxMove.Selected.xmm d _ 128 (by decide) (by decide) (fun a => ?_)
  refine FxMove.Selected.relative d extra which (fun _ _ hs => ?_)
  iterate 3 apply FxMove.Selected.branch d
  apply FxMove.Selected.cr4 d
  apply FxMove.Selected.cr0 d
  intro sel
  exact Fx.Selected.read (op := op) (k := l) (N := 128) sel d hs
    (by unfold UserAccess.Width; decide) canon (fun b => quadLow.xxFinish_sets op.legacy next reg a b)

omit inst in
theorem quadHighReg_sets (legacy : Prefix.Legacy s c) (a : Addr) (reg rm : BitVec 3) :
    Sets a (Instructions.PUNPCKHQDQ_XMMdq_XMMq a c 3 reg rm) := by
  unfold Instructions.PUNPCKHQDQ_XMMdq_XMMq
  refine (Uniform.readXMM _ 128 (by decide) (by decide)).thenSets (fun x => ?_)
  refine (Uniform.lift (calculateRM_run_of_mod3 rm c legacy.1.1.2.2.2.1)).thenSets (fun r => ?_)
  refine (Uniform.readXMM r 128 (by decide) (by decide)).thenSets (fun y => ?_)
  iterate 3 apply reject
  apply cr4
  apply cr0
  exact quadHigh.xxFinish_sets legacy a reg x y

theorem quadHighMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (md : BitVec 2) (reg rm : BitVec 3) (hm : md ≠ 3) :
    FxMove.Selected op k (Instructions.PUNPCKHQDQ_XMMdq_MEMdq (BitVec.add ip 2#64) c md reg rm) := by
  unfold Instructions.PUNPCKHQDQ_XMMdq_MEMdq
  refine FxMove.Selected.address d hm (fun _ _ next _ _ l canon which => ?_)
  refine FxMove.Selected.xmm d _ 128 (by decide) (by decide) (fun a => ?_)
  refine FxMove.Selected.relative d extra which (fun _ _ hs => ?_)
  iterate 3 apply FxMove.Selected.branch d
  apply FxMove.Selected.cr4 d
  apply FxMove.Selected.cr0 d
  intro sel
  exact Fx.Selected.read (op := op) (k := l) (N := 128) sel d hs
    (by unfold UserAccess.Width; decide) canon (fun b => quadHigh.xxFinish_sets op.legacy next reg a b)

theorem quadCase (R M : Form) (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s)
    (reg : ∀ r rm, Sets (BitVec.add ip 2#64) (R (BitVec.add ip 2#64) c 3 r rm))
    (mem : ∀ md r rm, md ≠ 3 → FxMove.Selected op k (M (BitVec.add ip 2#64) c md r rm))
    (b : BitVec 8) (form : op.RunsForm k (quadForm R M ip c b)) : PathReplay i s := by
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  unfold quadForm at form
  split at form
  · split at form
    · rename_i h
      rw [h] at form
      exact (reg _ _).replay op d next k form
    · rename_i h
      exact mem _ _ _ h form
  · exact FxMove.reg op d (Fx.Sets.invalid _) form

theorem op6C (op : Opcode i s true c ip 0x6c n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_6C ip c) := fun z v =>
    decodeLegacy1_run_of_opcode6C _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_6C ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_6C
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail
      (quadForm Instructions.PUNPCKLQDQ_XMMdq_XMMq Instructions.PUNPCKLQDQ_XMMdq_MEMdq ip c)
      (decode6C d.hardware.machine.env ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact quadCase _ _ op d (fun r rm => quadLowReg_sets op.legacy _ r rm)
      (fun md r rm hm => quadLowMem op d extra md r rm hm) b form

theorem op6D (op : Opcode i s true c ip 0x6d n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_6D ip c) := fun z v =>
    decodeLegacy1_run_of_opcode6D _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_6D ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_6D
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  rcases op.modRM d _ dispatch fail
      (quadForm Instructions.PUNPCKHQDQ_XMMdq_XMMq Instructions.PUNPCKHQDQ_XMMdq_MEMdq ip c)
      (decode6D d.hardware.machine.env ip c) with done | ⟨b,k,form⟩
  · exact done
  · exact quadCase _ _ op d (fun r rm => quadHighReg_sets op.legacy _ r rm)
      (fun md r rm hm => quadHighMem op d extra md r rm hm) b form

end Kernel.Proofs.Direct.UserInstr.Packed

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.packedPairs [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x60,0x61,0x62,0x63,0x64,0x65,0x66,0x67,0x68,0x69,0x6a,0x6b,0x6c,0x6d,0x74,0x75,0x76]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  have binary (h : x ∈ ([0x63,0x64,0x65,0x66,0x67,0x6b,0x74,0x75,0x76] : List (BitVec 8))) :
      PathReplay i s := by
    obtain ⟨f,dispatch⟩ := Packed.pairsBinary h
    exact Packed.Binary.replay f false dispatch op d extra
  have unpack (h : x ∈ ([0x60,0x61,0x62,0x68,0x69,0x6a] : List (BitVec 8))) :
      PathReplay i s := by
    obtain ⟨u,dispatch⟩ := Packed.pairsUnpack h
    exact Packed.Unpack.replay u dispatch op d extra
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact unpack (by decide)
  · exact unpack (by decide)
  · exact unpack (by decide)
  · exact binary (by decide)
  · exact binary (by decide)
  · exact binary (by decide)
  · exact binary (by decide)
  · exact binary (by decide)
  · exact unpack (by decide)
  · exact unpack (by decide)
  · exact unpack (by decide)
  · exact binary (by decide)
  · exact Packed.op6C op d extra
  · exact Packed.op6D op d extra
  · exact binary (by decide)
  · exact binary (by decide)
  · exact binary (by decide)

end Kernel.Proofs.Direct.UserInstr
