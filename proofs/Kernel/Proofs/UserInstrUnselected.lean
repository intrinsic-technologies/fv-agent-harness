import Kernel.Proofs.UserInstrMaps

namespace Kernel.Proofs.Direct.UserInstr.Prefix
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {i : Fin 16} {s : BusCpu} {n : Nat} {α β : Type}

theorem Variant.cpl {z : BusCpu} (v : Variant i s z) (m : Nat) :
    (afterFetches z m).CPL = s.CPL := by
  obtain ⟨st,r,es,_,rfl⟩ := v
  change (perturb s st r es).CPL = s.CPL
  rfl

theorem Variant.cr4 {z : BusCpu} (v : Variant i s z) (m : Nat) :
    (afterFetches z m).CR4 = s.CR4 := by
  obtain ⟨st,r,es,_,rfl⟩ := v
  change (perturb s st r es).CR4 = s.CR4
  rfl

theorem Variant.vmx {z : BusCpu} (v : Variant i s z) (m : Nat) :
    (afterFetches z m).VMX_Operation_Mode = s.VMX_Operation_Mode := by
  obtain ⟨st,r,es,_,rfl⟩ := v
  change (perturb s st r es).VMX_Operation_Mode = s.VMX_Operation_Mode
  rfl

theorem Variant.smm {z : BusCpu} (v : Variant i s z) (m : Nat) :
    (afterFetches z m).«SMM::In_SMM» = s.«SMM::In_SMM» := by
  obtain ⟨st,r,es,_,rfl⟩ := v
  change (perturb s st r es).«SMM::In_SMM» = s.«SMM::In_SMM»
  rfl

theorem ReadsUd.pure (x : α) : ReadsUd i s n (Pure.pure x : SM α) :=
  (Reads.done _ x fun _ => rfl).orUd

theorem ReadsUd.report : ReadsUd i s n (liftM (Report_Invalid_Opcode) : SM α) :=
  ⟨.error (.raised (.Exception_Info ⟨UD_Exception,0,0⟩)),n,
    fun _ eq => .inr (Except.error.inj eq).symm,fun _ _ => rfl⟩

theorem ReadsUd.lift (a : Result α) (x : α) (h : a = .ok x) :
    ReadsUd i s n (liftM a : SM α) := by
  subst h
  exact (Reads.done _ x fun _ => rfl).orUd

theorem ReadsUd.gp (code : BitVec 32) :
    ReadsUd i s n (liftM (Report_General_Protection_Exception code) : SM α) :=
  ⟨.error (.raised (.Exception_Info ⟨GP_Exception,0,code⟩)),n,
    fun _ eq => .inl ⟨_,(Except.error.inj eq).symm,.inl rfl⟩,fun _ _ => rfl⟩

theorem ReadsUd.state (k : BusCpu → SM α)
    (same : ∀ z, Variant i s z → ∀ m, k (afterFetches z m) = k s)
    (rest : ReadsUd i s n (k s)) : ReadsUd i s n ((MonadState.get : SM BusCpu) >>= k) := by
  obtain ⟨r,j,f,run⟩ := rest
  refine ⟨r,j,f,fun z v => ?_⟩
  refine (specM_bind_run _ _ (show (MonadState.get : SM BusCpu).run (afterFetches z n) =
    (.ok (afterFetches z n),afterFetches z n) from rfl)).trans ?_
  rw [same z v n]
  exact run z v

theorem ReadsUd.forIn {γ : Type} (l : List γ) (f : γ → PUnit → SM (ForInStep PUnit))
    (h : ∀ x b j, ReadsUd i s j (f x b)) : ReadsUd i s n (forIn l PUnit.unit f) := by
  induction l generalizing n with
  | nil => exact ReadsUd.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine ReadsUd.bind _ _ (h x _ n) ?_
    intro r j
    cases r with
    | done b => exact ReadsUd.pure _
    | yield b => exact ih

theorem ReadsUd.mode [Bindings] (mode : Mode s) (k : Bool → SM α)
    (rest : ReadsUd i s n (k true)) : ReadsUd i s n (In_64Bit_Mode >>= k) := by
  obtain ⟨r,j,f,run⟩ := rest
  exact ⟨r,j,f,fun z v => (specM_bind_run _ _ (mode.after v n)).trans (run z v)⟩

variable [inst : Bindings]

theorem ReadsUd.cpuidBit (env : Walk.PlatformControls inst) (leaf sub : BitVec 32)
    (reg : BitVec 2) (bit : BitVec 5) : ReadsUd i s n (CPUID_Bit leaf sub reg bit) := by
  obtain ⟨b,feat⟩ := env.features s
    ({ leaf := leaf, subleaf := sub, register := reg, bit := bit } : CPUID_Feature)
  refine ⟨.ok b,n,fun _ eq => by contradiction,fun z v => ?_⟩
  unfold CPUID_Bit
  exact readCPUIDFeature_run (reportsCPUFeature_of_sameControls (v.same n) feat)

open Lean Elab Tactic Meta in
elab "head_let" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let args := t.getAppArgs
  if args.isEmpty then throwError "head_let: no program"
  match args.back! with
  | .letE _ ty val body _ =>
    let target := Expr.letE `jp ty val (mkAppN t.getAppFn (args.pop.push body)) false
    let g ← g.replaceTargetDefEq target
    let (_,g) ← g.intro `jp
    replaceMainGoal [g]
  | _ => throwError "head_let: the program does not start with a local definition"

open Lean Elab Tactic Meta in
elab "known_call" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let args := t.getAppArgs
  if args.isEmpty then throwError "known_call: no program"
  let fn := args.back!.getAppFn
  unless fn.isFVar || fn.isConst do throwError "known_call: no named head"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let body := (← instantiateMVars d.type).getForallBody
    if body.getAppFn == t.getAppFn && body.getAppNumArgs == args.size &&
        body.getAppArgs.back!.getAppFn == fn then
      let gs ← withReducible (g.apply d.toExpr)
      replaceMainGoal gs
      return
  throwError "known_call: no hypothesis for this head"

syntax "reads_ud" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| reads_ud) => `(tactic| first
    | (head_let
       first
       | (have hjp : ∀ y j, Prefix.ReadsUd i s j (jp y) := by
            intro y j
            dsimp -zeta only [jp]
            reads_ud
          clear_value jp
          reads_ud)
       | (have hjp : ∀ y w j, Prefix.ReadsUd i s j (jp y w) := by
            intro y w j
            dsimp -zeta only [jp]
            reads_ud
          clear_value jp
          reads_ud)
       | (have hjp : ∀ y w u j, Prefix.ReadsUd i s j (jp y w u) := by
            intro y w u j
            dsimp -zeta only [jp]
            reads_ud
          clear_value jp
          reads_ud)
       | (clear_value jp; reads_ud))
    | with_reducible exact Prefix.ReadsUd.pure _
    | with_reducible exact Prefix.ReadsUd.report
    | with_reducible exact Prefix.ReadsUd.gp _
    | known_call
    | with_reducible exact Prefix.ReadsUd.cpuidBit env _ _ _ _
    | with_reducible exact (Prefix.Bytes.fetch mem _).orUd
    | with_reducible exact Prefix.Bytes.fetchBytes mem _ _
    | ((with_reducible refine Prefix.Bytes.immediate mem _ _ ?_); first | assumption | decide)
    | with_reducible exact Prefix.Bytes.addressBytes mem _ _ _
    | ((with_reducible refine Prefix.Bytes.operand mem _ _ _ ?_); first | assumption | decide)
    | ((with_reducible refine Prefix.Bytes.afterModRM mem _ _ _ _ ?_); first | assumption | decide)
    | with_reducible exact Prefix.rdpmc _
    | with_reducible exact Prefix.rsm _
    | with_reducible exact Prefix.cr4kl
    | ((with_reducible refine Prefix.ReadsUd.mode mode _ ?_); reads_ud)
    | (with_reducible refine Prefix.ReadsUd.ud _)
    | ((with_reducible refine Prefix.ReadsUd.state _ (by intro z v m; (try rw [v.cpl m]); (try rw [v.cr4 m]); (try rw [v.vmx m]); (try rw [v.smm m]); try rfl) ?_); reads_ud)
    | (with_reducible refine Prefix.ReadsUd.branch _ _ _ ?_ ?_) <;> reads_ud
    | (with_reducible refine Prefix.ReadsUd.bind _ _ ?_ (fun _ _ => ?_)) <;> reads_ud
    | exact Prefix.ReadsUd.lift _ _ rfl)

theorem unselected0 (env : Walk.PlatformControls inst) (mode : Mode s)
    (ip : Addr) (c : Instruction_Context) (x : BitVec 8) :
    ReadsUd i s n (Fault_Legacy_0_Unselected ip c x) := by
  unfold Fault_Legacy_0_Unselected
  reads_ud

theorem Bytes.fetchBytes (mem : Bytes i s) (ip : Addr) (count : Int) :
    ReadsUd i s n (Fetch_Bytes ip count) := by
  unfold Fetch_Bytes
  refine ReadsUd.bind _ _ (ReadsUd.forIn _ _ ?_) (fun _ _ => ReadsUd.pure _)
  intro x b j
  reads_ud

theorem Bytes.immediate (mem : Bytes i s) (ip : Addr) (size : Int) (pos : 0 ≤ size) :
    ReadsUd i s n (Fetch_Immediate ip size) := by
  unfold Fetch_Immediate
  rw [stdPositiveDivide_eq_pure pos (by decide),pure_bind]
  exact mem.fetchBytes _ _

theorem Bytes.addressBytes (mem : Bytes i s) (ip : Addr) (mod : BitVec 2) (rm : BitVec 3) :
    ReadsUd i s n (Fetch_Address_Bytes ip mod rm) := by
  unfold Fetch_Address_Bytes
  extract_lets d next
  clear_value d next
  reads_ud

theorem Bytes.afterModRM (mem : Bytes i s) (ip : Addr) (c : Instruction_Context)
    (modrm : BitVec 8) (size : Int) (pos : 0 ≤ size) :
    ReadsUd i s n (Fetch_After_ModRM ip c modrm size) := by
  unfold Fetch_After_ModRM Fetch_Address_Tail
  reads_ud

theorem Bytes.operand (mem : Bytes i s) (ip : Addr) (c : Instruction_Context)
    (size : Int) (pos : 0 ≤ size) : ReadsUd i s n (Fetch_Operand_Bytes ip c size) := by
  unfold Fetch_Operand_Bytes Fetch_After_ModRM Fetch_Address_Tail
  refine ReadsUd.bind _ _ (mem.fetch _).orUd (fun _ _ => ?_)
  reads_ud

omit inst in
theorem rdpmc [Bindings] (c : Instruction_Context) : ReadsUd i s n (RDPMC_Faults c) := by
  unfold RDPMC_Faults CR4.PCE
  reads_ud

omit inst in
theorem cr4kl [Bindings] : ReadsUd i s n (CR4.KL : SM Runtime.Bit) := by
  unfold CR4.KL
  reads_ud

omit inst in
theorem rsm [Bindings] (c : Instruction_Context) : ReadsUd i s n (RSM_Faults c) := by
  unfold RSM_Faults
  reads_ud

theorem unselected1 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) (x : BitVec 8) :
    ReadsUd i s n (Fault_Legacy_1_Unselected_1 ip c x) := by
  unfold Fault_Legacy_1_Unselected_1
  reads_ud

theorem unselected1' (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) (x : BitVec 8) :
    ReadsUd i s n (Fault_Legacy_1_Unselected_2 ip c x) := by
  unfold Fault_Legacy_1_Unselected_2
  reads_ud

def Stops (i : Fin 16) (s : BusCpu) (n : Nat) (msg : String) (a : SM α) : Prop :=
  ∃ e j, (Fault e ∨ e = ud ∨ e = .externalFailure msg) ∧
    ∀ z, Variant i s z → a.run (afterFetches z n) = (.error e,afterFetches z j)

omit inst in
theorem Stops.report {msg : String} (a : SM α)
    (run : ∀ t : BusCpu, a.run t = (.error (.externalFailure msg),t)) : Stops i s n msg a :=
  ⟨_,n,.inr (.inr rfl),fun _ _ => run _⟩

omit inst in
theorem Stops.bind {msg : String} (a : SM α) (k : α → SM β) (h : ReadsUd i s n a)
    (rest : ∀ x j, Stops i s j msg (k x)) : Stops i s n msg (a >>= k) := by
  obtain ⟨r,j,f,run⟩ := h
  cases r with
  | error e =>
    refine ⟨e,j,?_,fun z v => specM_bind_run_error _ _ (run z v)⟩
    exact (f e rfl).imp_right Or.inl
  | ok x =>
    obtain ⟨e,l,g,later⟩ := rest x j
    exact ⟨e,l,g,fun z v => (specM_bind_run _ _ (run z v)).trans (later z v)⟩

omit inst in
theorem Stops.branch {msg : String} (p : Prop) [Decidable p] (a b : SM α)
    (yes : Stops i s n msg a) (no : Stops i s n msg b) : Stops i s n msg (if p then a else b) := by
  split <;> assumption

omit inst in
theorem Stops.mode [Bindings] {msg : String} (mode : Mode s) (k : Bool → SM α)
    (rest : Stops i s n msg (k true)) : Stops i s n msg (In_64Bit_Mode >>= k) := by
  obtain ⟨e,j,f,run⟩ := rest
  exact ⟨e,j,f,fun z v => (specM_bind_run _ _ (mode.after v n)).trans (run z v)⟩

syntax "stops_ud " term:max : tactic

set_option hygiene false in
macro_rules
  | `(tactic| stops_ud $m) => `(tactic| first
    | (head_let
       first
       | (have hjp : ∀ y j, Prefix.Stops i s j $m (jp y) := by
            intro y j
            dsimp -zeta only [jp]
            stops_ud $m
          clear_value jp
          stops_ud $m)
       | (have hjp : ∀ y w j, Prefix.Stops i s j $m (jp y w) := by
            intro y w j
            dsimp -zeta only [jp]
            stops_ud $m
          clear_value jp
          stops_ud $m)
       | (have hjp : ∀ y w u j, Prefix.Stops i s j $m (jp y w u) := by
            intro y w u j
            dsimp -zeta only [jp]
            stops_ud $m
          clear_value jp
          stops_ud $m)
       | (clear_value jp; stops_ud $m))
    | with_reducible exact Prefix.Stops.report _ (fun _ => rfl)
    | known_call
    | ((with_reducible refine Prefix.Stops.mode mode _ ?_); stops_ud $m)
    | (with_reducible refine Prefix.Stops.branch _ _ _ ?_ ?_) <;> stops_ud $m
    | ((with_reducible refine Prefix.Stops.bind _ _ ?_ (fun _ _ => ?_)); reads_ud; stops_ud $m))

theorem legacy2a (env : Walk.PlatformControls inst) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) (x : BitVec 8) :
    ReadsUd i s n (Fault_Decode_Legacy_2_1 ip c x) := by
  unfold Fault_Decode_Legacy_2_1
  reads_ud

theorem legacy2b (env : Walk.PlatformControls inst) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) (x : BitVec 8) :
    ReadsUd i s n (Fault_Decode_Legacy_2_2 ip c x) := by
  unfold Fault_Decode_Legacy_2_2
  reads_ud

theorem legacy2c (env : Walk.PlatformControls inst) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) (x : BitVec 8) :
    ReadsUd i s n (Fault_Decode_Legacy_2_3 ip c x) := by
  unfold Fault_Decode_Legacy_2_3
  reads_ud

theorem legacy3a (env : Walk.PlatformControls inst) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) (x : BitVec 8) :
    ReadsUd i s n (Fault_Decode_Legacy_3_1 ip c x) := by
  unfold Fault_Decode_Legacy_3_1
  reads_ud

theorem legacy3b (env : Walk.PlatformControls inst) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) (x : BitVec 8) :
    ReadsUd i s n (Fault_Decode_Legacy_3_2 ip c x) := by
  unfold Fault_Decode_Legacy_3_2
  reads_ud

theorem mapLegacy2 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_Legacy_2 instruction" (Decode_Legacy_2 ip c) := by
  have f1 (x : BitVec 8) (j : Nat) : ReadsUd i s j (Fault_Decode_Legacy_2_1 ip c x) :=
    legacy2a env mem ip c x
  have f2 (x : BitVec 8) (j : Nat) : ReadsUd i s j (Fault_Decode_Legacy_2_2 ip c x) :=
    legacy2b env mem ip c x
  have f3 (x : BitVec 8) (j : Nat) : ReadsUd i s j (Fault_Decode_Legacy_2_3 ip c x) :=
    legacy2c env mem ip c x
  unfold Decode_Legacy_2
  stops_ud "unimplemented feature: unselected Decode_Legacy_2 instruction"

theorem mapLegacy3 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_Legacy_3 instruction" (Decode_Legacy_3 ip c) := by
  have f1 (x : BitVec 8) (j : Nat) : ReadsUd i s j (Fault_Decode_Legacy_3_1 ip c x) :=
    legacy3a env mem ip c x
  have f2 (x : BitVec 8) (j : Nat) : ReadsUd i s j (Fault_Decode_Legacy_3_2 ip c x) :=
    legacy3b env mem ip c x
  unfold Decode_Legacy_3
  stops_ud "unimplemented feature: unselected Decode_Legacy_3 instruction"

theorem mapVex1 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_VEX_1 instruction" (Decode_VEX_1 ip c) := by
  unfold Decode_VEX_1
  stops_ud "unimplemented feature: unselected Decode_VEX_1 instruction"

theorem mapVex2 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_VEX_2 instruction" (Decode_VEX_2 ip c) := by
  unfold Decode_VEX_2
  stops_ud "unimplemented feature: unselected Decode_VEX_2 instruction"

theorem mapVex3 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_VEX_3 instruction" (Decode_VEX_3 ip c) := by
  unfold Decode_VEX_3
  stops_ud "unimplemented feature: unselected Decode_VEX_3 instruction"

theorem mapVex4 (_env : Walk.PlatformControls inst) (_mode : Mode s) (_mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_VEX_4 instruction" (Decode_VEX_4 ip c) := by
  unfold Decode_VEX_4
  stops_ud "unimplemented feature: unselected Decode_VEX_4 instruction"

theorem mapVex5 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_VEX_5 instruction" (Decode_VEX_5 ip c) := by
  unfold Decode_VEX_5
  stops_ud "unimplemented feature: unselected Decode_VEX_5 instruction"

theorem mapVex6 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_VEX_6 instruction" (Decode_VEX_6 ip c) := by
  unfold Decode_VEX_6
  stops_ud "unimplemented feature: unselected Decode_VEX_6 instruction"

theorem mapVex7 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_VEX_7 instruction" (Decode_VEX_7 ip c) := by
  unfold Decode_VEX_7
  stops_ud "unimplemented feature: unselected Decode_VEX_7 instruction"

theorem mapEvex1 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_EVEX_1 instruction" (Decode_EVEX_1 ip c) := by
  unfold Decode_EVEX_1
  stops_ud "unimplemented feature: unselected Decode_EVEX_1 instruction"

theorem mapEvex2 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_EVEX_2 instruction" (Decode_EVEX_2 ip c) := by
  unfold Decode_EVEX_2
  stops_ud "unimplemented feature: unselected Decode_EVEX_2 instruction"

theorem mapEvex3 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_EVEX_3 instruction" (Decode_EVEX_3 ip c) := by
  unfold Decode_EVEX_3
  stops_ud "unimplemented feature: unselected Decode_EVEX_3 instruction"

theorem mapEvex4 (_env : Walk.PlatformControls inst) (_mode : Mode s) (_mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_EVEX_4 instruction" (Decode_EVEX_4 ip c) := by
  unfold Decode_EVEX_4
  stops_ud "unimplemented feature: unselected Decode_EVEX_4 instruction"

theorem mapEvex5 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_EVEX_5 instruction" (Decode_EVEX_5 ip c) := by
  unfold Decode_EVEX_5
  stops_ud "unimplemented feature: unselected Decode_EVEX_5 instruction"

theorem mapEvex6 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_EVEX_6 instruction" (Decode_EVEX_6 ip c) := by
  unfold Decode_EVEX_6
  stops_ud "unimplemented feature: unselected Decode_EVEX_6 instruction"

theorem mapEvex7 (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    (ip : Addr) (c : Instruction_Context) :
    Stops i s n "unimplemented feature: unselected Decode_EVEX_7 instruction" (Decode_EVEX_7 ip c) := by
  unfold Decode_EVEX_7
  stops_ud "unimplemented feature: unselected Decode_EVEX_7 instruction"

theorem unselected (env : Walk.PlatformControls inst) (mode : Mode s) (mem : Bytes i s)
    {map : Instruction_Map} {msg : String} (h : gapMessage map = some msg)
    (ip : Addr) (c : Instruction_Context) : Stops i s n msg (gapDecoder map ip c) := by
  cases map <;> simp only [gapMessage, reduceCtorEq, Option.some.injEq] at h <;>
    first | contradiction | subst msg
  all_goals first
    | exact mapLegacy2 env mode mem ip c
    | exact mapLegacy3 env mode mem ip c
    | exact mapVex1 env mode mem ip c
    | exact mapVex2 env mode mem ip c
    | exact mapVex3 env mode mem ip c
    | exact mapVex4 env mode mem ip c
    | exact mapVex5 env mode mem ip c
    | exact mapVex6 env mode mem ip c
    | exact mapVex7 env mode mem ip c
    | exact mapEvex1 env mode mem ip c
    | exact mapEvex2 env mode mem ip c
    | exact mapEvex3 env mode mem ip c
    | exact mapEvex4 env mode mem ip c
    | exact mapEvex5 env mode mem ip c
    | exact mapEvex6 env mode mem ip c
    | exact mapEvex7 env mode mem ip c

def PStops (i : Fin 16) (s : BusCpu) (n : Nat) (msg : String) (a : PM α) : Prop :=
  ∃ e j, (Fault e ∨ e = ud ∨ e = .externalFailure msg) ∧
    ∀ z, Variant i s z → a.run (afterFetches z n) = some (.error e,afterFetches z j)

omit inst in
theorem PStops.report {msg : String} (a : PM α)
    (run : ∀ t : BusCpu, a.run t = some (.error (.externalFailure msg),t)) :
    PStops i s n msg a :=
  ⟨_,n,.inr (.inr rfl),fun _ _ => run _⟩

omit inst in
theorem PStops.lift {msg : String} (a : SM α) (k : α → PM β) (h : ReadsUd i s n a)
    (rest : ∀ x j, PStops i s j msg (k x)) : PStops i s n msg (Runtime.liftTotal a >>= k) := by
  obtain ⟨r,j,f,run⟩ := h
  cases r with
  | error e =>
    refine ⟨e,j,(f e rfl).imp_right Or.inl,fun z v => ?_⟩
    exact partialSpecM_bind_run_error _ _ (congrArg some (run z v))
  | ok x =>
    obtain ⟨e,l,g,later⟩ := rest x j
    exact ⟨e,l,g,fun z v => (partialSpecM_liftTotal_bind_run _ _ (run z v)).trans (later z v)⟩

end Kernel.Proofs.Direct.UserInstr.Prefix
