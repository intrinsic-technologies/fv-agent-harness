import Kernel.Proofs.UserInstrX87EvenMem
import Kernel.Proofs.UserInstrX87EvenOps

namespace Kernel.Proofs.Direct.UserInstr.Fx.X87Even
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

theorem preReadSTi : Pre (FP87.Read_STi 0 : Action F80_Type) :=
  ⟨fun t => t.FP87[fprIndex (fswTop t.FP87_Status + 0)],fun t => t.FP87_Status,
    fun t => readSTi_run t 0 0 rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem stRun (t : BusCpu) (k : Int) (i : BitVec 3) (hk : k = (i.toNat : Int)) :
    (X86.Helpers.ST k : Action F80_Type).run t =
      (.ok t.FP87[fprIndex (fswTop t.FP87_Status + i)],
       {t with FP87_Status := if ftwTag t.FP87_Tag_Word (fswTop t.FP87_Status + i) = 3 then
          Runtime.setSlice t.FP87_Status 6 1 1 else t.FP87_Status}) := by
  by_cases he : ftwTag t.FP87_Tag_Word (fswTop t.FP87_Status + i) = 3
  · simp only [he,↓reduceIte]
    subst hk
    unfold X86.Helpers.ST
    simp only [assert_of_true (by simp [toNat3_lt] : decide ((i.toNat : Int) < 8) = true),
      pure_bind]
    refine (specM_bind_run _ _ (fp87StatusTOP_run _)).trans ?_
    simp only [stdAddInt_eq_ok _ _ (by decide : (0 : Int) ≤ 3),liftM_ok,pure_bind,unsigned_eq,
      toNat_add_ofInt _ _ (rfl : Int.toNat 3 = 3),sliceElement_tag]
    simp only [← toNat_add3]
    refine (specM_bind_run _ _ rfl).trans ?_
    have he' : (BitVec.extractLsb' ((fswTop t.FP87_Status + i).toNat * 2) 2 t.FP87_Tag_Word == 3) =
        true := by simpa [ftwTag] using he
    simp only [he',↓reduceIte]
    refine (specM_bind_run _ _ rfl).trans ?_
    exact fp87Get_run _ _ _ rfl
  · simp only [he,↓reduceIte]
    exact st_run t k i hk he

theorem preST : Pre (X86.Helpers.ST 0 : Action F80_Type) :=
  ⟨fun t => t.FP87[fprIndex (fswTop t.FP87_Status + 0)],
    fun t => if ftwTag t.FP87_Tag_Word (fswTop t.FP87_Status + 0) = 3 then
      Runtime.setSlice t.FP87_Status 6 1 1 else t.FP87_Status,
    fun t => stRun t 0 0 rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem flaggedFinite {y : F80_Type} {d : Bool} (h : Flagged y d) :
    d = true → Arith.finite (fp87Class y) = true := by
  intro hd
  rcases h hd with e | e <;> rw [e] <;> rfl

set_option hygiene false in
macro "x87_handler" : tactic => `(tactic| (
  constructor
  · intro e
    rcases e with _|_|_|_|_|_|(f|f|f)
    all_goals try (left; intro t; rfl; done)
    by_cases hb : ((f.vector == GP_Exception) || (f.vector == SS_Exception) ||
        (f.vector == PF_Exception) || (f.vector == AC_Exception)) = true
    · right
      intro t
      dsimp only
      simp only [pure_bind,hb,↓reduceIte]
      rfl
    · left
      intro t
      dsimp only
      simp only [pure_bind,hb,Bool.false_eq_true,↓reduceIte]
      rfl
  · rintro e ⟨⟨vec,a,b⟩,rfl,hv⟩ t
    dsimp only at hv
    rcases hv with rfl|rfl|rfl|rfl <;> rfl))

set_option hygiene false in
macro "x87_float" w:num : tactic => `(tactic| (
  simp only [fp87ConvertFromFloat_eq32,fp87ConvertFromFloat_eq64,liftM_ok,pure_bind]
  have fl := Kernel.Proofs.Direct.UserInstr.Fx.X87Even.flaggedOk $w (by decide) v
  generalize x87FromFloat (size := $w) v = p at fl ⊢
  obtain ⟨y,den⟩ := p
  dsimp only at fl ⊢))

macro "x87_integer" : tactic => `(tactic|
  simp only [fp87ConvertFromInteger_eq16,fp87ConvertFromInteger_eq32,liftM_ok,pure_bind])

macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FADD_Convert) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.faddConvert _ (by x87_flag)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FSUB_Convert) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fsubConvert _ (by x87_flag)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FSUBR_Convert) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fsubrConvert _ (by x87_flag)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FMUL_Convert) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fmulConvert _ (by x87_flag)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FDIV_Convert) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fdivConvert _ (by x87_flag)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FDIVR_Convert) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.fdivrConvert _ (by x87_flag)) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FCOM_Convert) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.fcomConvert _ _ _
      (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.flaggedFinite (by x87_flag))) (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Instructions.Operations.FCOM) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.fcom _ _ _ _) (fun _ => ?_))
macro_rules | `(tactic| x87_leaf_rule X86.Helpers.FP87.Update_Instruction_Info) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.Uniform.info ‹_› _ _ _ _ _
    (fun _ => ⟨_,UserAccess.SegmentOK.toSegAccess ‹_›⟩))

set_option hygiene false in
macro "x87_mem" instr:ident dispatch:ident sel:ident pre:term:max opc:num
    conv:tactic : tactic => `(tactic| (
  refine (?_ : Kernel.Proofs.Direct.UserInstr.Fx.X87Even.At op (afterFetches · k)
    ($instr (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3) (b.extractLsb' 0 3)
      $opc)) ?_
  · unfold $instr:ident
    try dsimp only
    refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.At.address d md
      (fun off seg next rip rsp l can which => ?_)
    try dsimp only
    refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.At.relative d extra which (fun a pa hs => ?_)
    refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.At.lock d ?_
    refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.At.enabled d ?_
    refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.At.pending d ?_
    refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.At.get
      (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) ?_
    try dsimp only
    refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.At.tryRead d hs
      (by unfold UserAccess.Width; decide) $pre (by x87_handler) can (fun x v => ?_)
    apply Kernel.Proofs.Direct.UserInstr.Fx.X87Even.Sets.handled ?_ (by x87_handler)
    $conv
    refine (Kernel.Proofs.Direct.UserInstr.Fx.Sets.next _).thenUniform (fun _ => ?_)
    x87_run
  · intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [$dispatch _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some ($sel _ _ ip c b md reg (d.mode.after v k)
      (Kernel.Proofs.Direct.UserInstr.features env _) (read z v))))

end Kernel.Proofs.Direct.UserInstr.Fx.X87Even
