import Kernel.Proofs.UserInstrControlMemoryGroup
import Kernel.Proofs.UserInstrX87OddReadable
import Kernel.Proofs.FxStateControl
import Kernel.Proofs.FxStateTags
import Kernel.Proofs.FxStateLanes
import Kernel.Proofs.FxStateMemory
import Kernel.Proofs.FxStateUserInstrStatus
import Kernel.Proofs.FxStateUserInstrStack
import Kernel.Proofs.Canonical
import Kernel.Proofs.UserAccessRequest

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

local macro "rs_mod" : tactic => `(tactic| (
  refine Fx.Uniform.modify _ ?_ ?_ <;> intros <;> first | rfl | exact ⟨rfl,rfl,.refl _,id⟩))

omit inst in
theorem rsOffset (ea : Addr) (off asz : Int) (hasz : asz = 32 ∨ asz = 64) :
    ∃ v, Calculate_Offset ea off asz = .ok v := by
  rcases hasz with rfl | rfl
  · exact ⟨_,rfl⟩
  · exact ⟨_,FxState.offset64 ea off⟩

section stage
variable {op : Opcode i s true c ip x n j keep} {t : BusCpu} {e : MemEffect}

theorem rsHardware (d : DecoderState inst i s) (good : X87Odd.Good i s t e)
    (v : Prefix.Variant i s z) : UserState.Hardware inst i (Fx.assign (e.apply z) t) :=
  UserAccess.variantHardware (X87Odd.accessAt d good).hardware (X87Odd.variantAt good v)

theorem rsHw {α : Type} {a : Fx.Action α} {g : α → Fx.Action Unit} (d : DecoderState inst i s)
    (stage : X87Odd.Stage op t e (a >>= g)) (good : X87Odd.Good i s t e) (y : α)
    (run : ∀ X, UserState.Hardware inst i X → a.run X = (.ok y,X)) :
    X87Odd.Stage op t e (g y) := fun z v =>
  (stage z v).trans (congrArg some (specM_bind_run _ _ (run _ (rsHardware d good v))))

theorem rsU {α : Type} {a : Fx.Action α} {g : α → Fx.Action Unit} (d : DecoderState inst i s)
    (stage : X87Odd.Stage op t e (a >>= g)) (good : X87Odd.Good i s t e)
    (can : Canonical t.Next_IP) (u : Fx.Uniform a)
    (cont : ∀ y t', X87Odd.Good i s t' e → Canonical t'.Next_IP →
      X87Odd.Stage op t' e (g y) → PathReplay i s) : PathReplay i s :=
  X87Odd.Stage.uniform d stage good u fun y t' good' nx st =>
    cont y t' good' (by rw [nx]; exact can) st

theorem rsErr {α : Type} {a : Fx.Action α} {g : α → Fx.Action Unit} {err : Prefix.Error}
    (d : DecoderState inst i s) (stage : X87Odd.Stage op t e (a >>= g))
    (good : X87Odd.Good i s t e) (cause : Fx.Stops err) (run : ∀ X, a.run X = (.error err,X)) :
    PathReplay i s :=
  X87Odd.Stage.fault op d good cause fun z v =>
    (stage z v).trans (congrArg some (specM_bind_run_error _ _ (run _)))

theorem rsAssoc {α β : Type} {a : Fx.Action α} {f : α → Fx.Action β} {g : β → Fx.Action Unit}
    (stage : X87Odd.Stage op t e ((a >>= f) >>= g)) :
    X87Odd.Stage op t e (a >>= fun y => f y >>= g) := by
  intro z v
  rw [stage z v,bind_assoc]

theorem rsThen {p : Prop} [Decidable p] {A B : Fx.Action Unit}
    (stage : X87Odd.Stage op t e (if p then A else B)) (h : p) : X87Odd.Stage op t e A := by
  intro z v
  rw [stage z v]
  split
  · rfl
  · contradiction

theorem rsElse {p : Prop} [Decidable p] {A B : Fx.Action Unit}
    (stage : X87Odd.Stage op t e (if p then A else B)) (h : ¬p) : X87Odd.Stage op t e B := by
  intro z v
  rw [stage z v]
  split
  · contradiction
  · rfl

theorem rsLinear {seg : Segment} {off lin : Addr} {g : Addr → Fx.Action Unit}
    (d : DecoderState inst i s) (good : X87Odd.Good i s t e)
    (stage : X87Odd.Stage op t e (get >>= fun st => Compute_Linear_Address seg off st.CS >>= g))
    (access : SegAccess seg off lin) : X87Odd.Stage op t e (g lin) := by
  intro z v
  have hw := rsHardware d good v
  refine (stage z v).trans (congrArg some ?_)
  have hg : (get : Fx.Action BusCpu).run (Fx.assign (e.apply z) t) =
      (.ok (Fx.assign (e.apply z) t),Fx.assign (e.apply z) t) := rfl
  exact (specM_bind_run _ _ hg).trans
    (specM_bind_run _ _ (access.linear _ _ hw.flat hw.machine.lma))

theorem rsLoad (d : DecoderState inst i s) {seg : Segment} {ea : Addr} {q asz : Int} {N : Nat}
    {g : BitVec N → Fx.Action Unit} (hasz : asz = 32 ∨ asz = 64)
    (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p) (w : UserAccess.Width N)
    (stage : X87Odd.Stage op t e (do
      let v ← Logical_Mem_Read seg (← Calculate_Offset ea q asz) N .Memory_Read .Normal_Alignment
        false
      g v))
    (good : X87Odd.Good i s t e)
    (cont : ∀ v, X87Odd.Good i s (dataAccess t "load") (X87Odd.loaded e) →
      X87Odd.Stage op (dataAccess t "load") (X87Odd.loaded e) (g v) → PathReplay i s) :
    PathReplay i s := by
  obtain ⟨o,ho⟩ := rsOffset ea q asz hasz
  obtain ⟨a,hs⟩ := segOK o
  exact X87Odd.Stage.read d (X87Odd.Stage.step stage o (fun X => liftM_run_of_ok ho X)) good hs w
    (.inl rfl) fun v st => cont v good.load st

theorem rsBody (d : DecoderState inst i s) {seg : Segment} {ea : Addr} {asz base : Int} {N : Nat}
    {wr : Int → BitVec N → Fx.Action Unit} {h : ForInStep PUnit → Fx.Action Unit}
    (hasz : asz = 32 ∨ asz = 64) (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p)
    (w : UserAccess.Width N) (y : Int) (u : ∀ v, Fx.Uniform (wr y v))
    (good : X87Odd.Good i s t e) (can : Canonical t.Next_IP)
    (stage : X87Odd.Stage op t e ((do
      wr y (← Logical_Mem_Read seg (← Calculate_Offset ea (base + y * 16) asz) N .Memory_Read
        .Normal_Alignment false)
      pure (ForInStep.yield PUnit.unit)) >>= h))
    (cont : ∀ t' e', X87Odd.Good i s t' e' → Canonical t'.Next_IP →
      X87Odd.Stage op t' e' (h (.yield PUnit.unit)) → PathReplay i s) : PathReplay i s := by
  obtain ⟨o,ho⟩ := rsOffset ea (base + y * 16) asz hasz
  obtain ⟨a,hs⟩ := segOK o
  have st := rsAssoc stage
  have st := X87Odd.Stage.step st o (fun X => liftM_run_of_ok ho X)
  have st := rsAssoc st
  refine X87Odd.Stage.read d st good hs w (.inl rfl) fun v st => ?_
  have st := rsAssoc st
  refine rsU d st good.load can (u v) fun _ t' good' can' st => ?_
  exact cont t' _ good' can' (X87Odd.Stage.step st _ (fun X => rfl))

theorem rsLoop {body : Int → PUnit → Fx.Action (ForInStep PUnit)} {g : PUnit → Fx.Action Unit} :
    ∀ (xs : List Int),
    (∀ y ∈ xs, ∀ t e (h : ForInStep PUnit → Fx.Action Unit), X87Odd.Good i s t e →
      Canonical t.Next_IP → X87Odd.Stage op t e (body y PUnit.unit >>= h) →
      (∀ t' e', X87Odd.Good i s t' e' → Canonical t'.Next_IP →
        X87Odd.Stage op t' e' (h (.yield PUnit.unit)) → PathReplay i s) → PathReplay i s) →
    (∀ t e, X87Odd.Good i s t e → Canonical t.Next_IP → X87Odd.Stage op t e (g PUnit.unit) →
      PathReplay i s) →
    ∀ t e, X87Odd.Good i s t e → Canonical t.Next_IP →
      X87Odd.Stage op t e (forIn xs PUnit.unit body >>= g) → PathReplay i s := by
  intro xs
  induction xs with
  | nil =>
    intro _ done t e good can stage
    rw [List.forIn_nil,pure_bind] at stage
    exact done t e good can stage
  | cons y ys ih =>
    intro step done t e good can stage
    rw [List.forIn_cons,bind_assoc] at stage
    refine step y (List.mem_cons.mpr (.inl rfl)) t e _ good can stage ?_
    intro t' e' good' can' stage'
    exact ih (fun w hw => step w (List.mem_cons.mpr (.inr hw))) done t' e' good' can' stage'

theorem rsLanes (d : DecoderState inst i s) {seg : Segment} {ea : Addr} {asz : Int}
    (hasz : asz = 32 ∨ asz = 64) (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p)
    (tag : BitVec 32) (good : X87Odd.Good i s t e) (can : Canonical t.Next_IP)
    (stage : X87Odd.Stage op t e (do
      FP87.Process_Exceptions (← FP87_Status.Exception_Flags)
      let fp_offset : Int := 32
      for i in Runtime.intRange (0 : Int) (7 : Int) do
        ST_write i (← Logical_Mem_Read seg (← Calculate_Offset ea (fp_offset + i * 16) asz) 80
          .Memory_Read .Normal_Alignment false)
      FP87_Tag_Word.assign (← FP87.Expand_Abridged_Tag_Word (Runtime.BitSlice.get tag 0 8))
      if ((← X86.CR4.OSFXSR) == 0b1) then
        let xmm_offset : Int := 160
        let num_xmm_regs : Int ← do
          if (← In_64Bit_Mode) then
            pure 16
          else
            pure 8
        for i in Runtime.intRange (0 : Int) (num_xmm_regs - 1) do
          XMM_write i (← Logical_Mem_Read seg (← Calculate_Offset ea (xmm_offset + i * 16) asz)
            128 .Memory_Read .Normal_Alignment false))) :
    PathReplay i s := by
  refine rsU d stage good can Fx.Uniform.flags fun f t1 g1 c1 st => ?_
  refine rsU d st g1 c1 (Fx.Uniform.process f) fun _ t2 g2 c2 st => ?_
  refine rsLoop _ ?_ ?_ t2 e g2 c2 st
  · intro y hy t e h good can st cont
    have k := FxState.in_loop hy
    exact rsBody (N := 80) d hasz segOK (by unfold UserAccess.Width; omega) y
      (fun v => Fx.Uniform.writeSTi y ⟨k.1,by omega⟩ v) good can st cont
  intro t3 e3 g3 c3 st
  refine rsU d st g3 c3 (Fx.Uniform.read (fun X => FxState.expand_run X _) (fun _ _ => rfl))
    fun _ t4 g4 c4 st => ?_
  refine rsU d st g4 c4 (by rs_mod) fun _ t5 g5 c5 st => ?_
  have st := rsHw d st g5 (1#1) fun X hw => by
    change (Except.ok (X.CR4.extractLsb' 9 1),X) = _
    rw [hw.machine.cr4]
    rfl
  have st := rsThen st (by decide)
  have st := rsHw d st g5 true fun X hw => in64BitMode_of_flatCode64 hw.flat hw.machine.lma
  have st := rsThen st rfl
  have st := X87Odd.Stage.step st _ (fun X => rfl)
  refine rsLoop _ ?_ ?_ t5 e3 g5 c5 st
  · intro y hy t e h good can st cont
    have k := FxState.in_loop hy
    exact rsBody (N := 128) d hasz segOK (by unfold UserAccess.Width; omega) y
      (fun v => Fx.Uniform.effect (fun X => FxState.xmm_write X y ⟨k.1,by omega⟩ v)
        (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)) good can st cont
  intro t6 e6 g6 c6 st
  exact X87Odd.Stage.finish d st g6 (Fx.Uniform.pure ()) c6

theorem rsOperation (d : DecoderState inst i s) (is64 : Bool) {seg : Segment} {ea : Addr}
    {asz : Int} (hasz : asz = 32 ∨ asz = 64) (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p)
    (good : X87Odd.Good i s t e) (can : Canonical t.Next_IP)
    (stage : X87Odd.Stage op t e (Instructions.Operations.FXRSTOR is64 seg ea asz)) :
    PathReplay i s := by
  have env := d.hardware.machine.env
  have hc : (asz == 16 || asz == 32 || asz == 64) = true := by
    rcases hasz with h | h <;> rw [h] <;> rfl
  unfold Instructions.Operations.FXRSTOR at stage
  have st := X87Odd.Stage.step stage () (fun X => by rw [assert_of_true hc]; try rfl)
  obtain ⟨lin,hlin⟩ := segOK ea
  have st := rsLinear d good st hlin.toSegAccess
  have st := rsHw d st good false (fun X hw => hw.machine.align)
  have st := rsElse st (by decide)
  obtain ⟨q,ha⟩ : ∃ q, Is_Aligned (n := 64) lin 16 = .ok q := ⟨_,isAligned_eq lin (by decide)⟩
  have st := X87Odd.Stage.step st q (fun X => liftM_run_of_ok ha X)
  cases q
  · have st := rsThen st (by decide)
    have st := X87Odd.Stage.step st _ (fun X => rfl)
    exact rsErr d st good (.trap _ (by decide)) (fun X => rfl)
  have st := rsElse st (by decide)
  obtain ⟨o511,h511⟩ := rsOffset ea 511 asz hasz
  have st := X87Odd.Stage.step st o511 (fun X => liftM_run_of_ok h511 X)
  obtain ⟨a511,s511⟩ := segOK o511
  refine X87Odd.Stage.readable (N := 8) d st good s511 (by unfold UserAccess.Width; omega) ?_
  intro st
  have g0 : X87Odd.Good i s (afterFetches t 1) e := ⟨good.safe,good.mx,good.confined⟩
  refine rsLoad (N := 32) d hasz segOK (by unfold UserAccess.Width; omega) st g0
    fun cw g1 st => ?_
  refine rsLoad (N := 32) d hasz segOK (by unfold UserAccess.Width; omega) st g1
    fun tag g2 st => ?_
  refine rsLoad (N := 64) d hasz segOK (by unfold UserAccess.Width; omega) st g2
    fun fip g3 st => ?_
  refine rsLoad (N := 64) d hasz segOK (by unfold UserAccess.Width; omega) st g3
    fun fdp g4 st => ?_
  refine rsLoad (N := 32) d hasz segOK (by unfold UserAccess.Width; omega) st g4
    fun mx g5 st => ?_
  by_cases valid : FxState.ValidMXCSR mx
  case neg =>
    exact rsErr (err := Fx.gp) d st g5 (.trap ⟨GP_Exception,0,0⟩ (by decide))
      (fun X => by rw [Fx.reserved mx valid]; try rfl)
  have st := X87Odd.Stage.step st () (fun X => by rw [FxState.check_mxcsr valid]; try rfl)
  refine rsU d st g5 can (by
      refine Fx.Uniform.modify _ ?_ ?_ <;> intros
      · exact ⟨rfl,rfl,.refl _,fun _ => valid⟩
      · rfl) fun _ t1 g6 c1 st => ?_
  refine rsU d st g6 c1 (by rs_mod) fun _ t2 g7 c2 st => ?_
  refine rsU d st g7 c2 (by rs_mod) fun _ t3 g8 c3 st => ?_
  refine rsU d st g8 c3 (Fx.Uniform.value (fun _ => rfl)) fun _ t4 g9 c4 st => ?_
  refine rsU d st g9 c4 (by rs_mod) fun _ t5 g10 c5 st => ?_
  refine rsU d st g10 c5 (by rs_mod) fun _ t6 g11 c6 st => ?_
  refine rsU d st g11 c6 (by rs_mod) fun _ t7 g12 c7 st => ?_
  refine rsU d st g12 c7 (by rs_mod) fun _ t8 g13 c8 st => ?_
  refine rsU d st g13 c8 (by rs_mod) fun _ t9 g14 c9 st => ?_
  cases is64
  · have st := rsElse st (by decide)
    refine rsU d st g14 c9 (Fx.Uniform.value (fun _ => rfl)) fun _ t10 g15 c10 st => ?_
    refine rsU d st g15 c10 (by rs_mod) fun _ t11 g16 c11 st => ?_
    refine rsU d st g16 c11 (by rs_mod) fun _ t12 g17 c12 st => ?_
    refine rsU d st g17 c12 (Fx.Uniform.value (fun _ => rfl)) fun _ t13 g18 c13 st => ?_
    refine rsU d st g18 c13 (by rs_mod) fun _ t14 g19 c14 st => ?_
    refine rsU d st g19 c14 (by rs_mod) fun _ t15 g20 c15 st => ?_
    exact rsLanes d hasz segOK tag g20 c15 st
  · have st := rsThen st rfl
    refine rsU d st g14 c9 (Fx.Uniform.lift (FxState.canonicalIP_run (FxState.linear48 env) fip))
      fun _ t10 g15 c10 st => ?_
    refine rsU d st g15 c10 (by rs_mod) fun _ t11 g16 c11 st => ?_
    refine rsU d st g16 c11 (Fx.Uniform.value (fun _ => rfl)) fun _ t12 g17 c12 st => ?_
    refine rsU d st g17 c12 (by rs_mod) fun _ t13 g18 c13 st => ?_
    refine rsU d st g18 c13 (by rs_mod) fun _ t14 g19 c14 st => ?_
    refine rsU d st g19 c14 (Fx.Uniform.value (fun _ => rfl)) fun _ t15 g20 c15 st => ?_
    refine rsU d st g20 c15 (by rs_mod) fun _ t16 g21 c16 st => ?_
    exact rsLanes d hasz segOK tag g21 c16 st

end stage

section form
variable {op : Opcode i s true c ip x n j keep}

theorem rsEnabled (d : DecoderState inst i s) {act : Fx.Action Unit}
    (cont : Selected op k act) :
    Selected op k (do
      if (not (← FP87.Is_Enabled)) then
        liftM (Report_Not_Available_Exception)
      act) := by
  have ok (z : BusCpu) (v : Prefix.Variant i s z) :
      Prelude.CR0.SSEEnabled (afterFetches z k).CR0 := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    change Prelude.CR0.SSEEnabled s.CR0
    rw [d.hardware.machine.cr0]
    exact ⟨rfl,rfl⟩
  intro decode
  apply cont
  intro z v
  rw [decode z v]
  apply congrArg some
  spec_bind_with (isEnabled_run (ok z v))
  rfl

theorem rsRestoreForm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.FXRSTOR_MEMmfpxenv (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.FXRSTOR_MEMmfpxenv
  refine Selected.address d hm (fun _ seg next _ _ l canon which => ?_)
  have segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p := fun q => extra.segment d op.legacy which q
  refine Selected.relative d extra which (fun ea _ _ => ?_)
  repeat apply Selected.branch d
  apply rsEnabled d
  intro decode
  exact rsOperation (op := op) d false op.legacy.address segOK ((X87Odd.Good.start i s l).next next) canon
    (X87Odd.Stage.next (X87Odd.Stage.start (op := op) decode))

theorem rsRestore64Form (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.FXRSTOR64_MEMmfpxenv (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.FXRSTOR64_MEMmfpxenv
  refine Selected.address d hm (fun _ seg next _ _ l canon which => ?_)
  have segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p := fun q => extra.segment d op.legacy which q
  refine Selected.relative d extra which (fun ea _ _ => ?_)
  repeat apply Selected.branch d
  apply rsEnabled d
  intro decode
  exact rsOperation (op := op) d true op.legacy.address segOK ((X87Odd.Good.start i s l).next next) canon
    (X87Odd.Stage.next (X87Odd.Stage.start (op := op) decode))

end form

end Kernel.Proofs.Direct.UserInstr.FxMove
