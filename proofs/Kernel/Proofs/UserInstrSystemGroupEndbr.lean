import Kernel.Proofs.UserInstrNop
import Kernel.Proofs.UserInstrVex
import X86Proofs.Step.Decode.Legacy1Opcode1E
import X86Proofs.Instructions.Endbr64.Form

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace Endbr

def repCanon (r : Int) : Int :=
  if r == 243 then 243 else if r == 0 then 0 else if r == 242 then 242 else 1

private theorem beq_false {r k : Int} (h : r ≠ k) : (r == k) = false := by
  cases e : (r == k)
  · rfl
  · exact absurd (beq_iff_eq.mp e) h

theorem repCanon_beq (r k : Int) (hk : k = 243 ∨ k = 0 ∨ k = 242) :
    (repCanon r == k) = (r == k) := by
  by_cases a1 : r = 243
  · subst a1
    rcases hk with rfl | rfl | rfl <;> first | rfl | decide
  by_cases a2 : r = 0
  · subst a2
    rcases hk with rfl | rfl | rfl <;> first | rfl | decide
  by_cases a3 : r = 242
  · subst a3
    rcases hk with rfl | rfl | rfl <;> first | rfl | decide
  have one : repCanon r = 1 := by
    unfold repCanon
    rw [beq_false a1,beq_false a2,beq_false a3] <;> rfl
  rw [one]
  rcases hk with rfl | rfl | rfl
  · rw [beq_false a1] <;> rfl
  · rw [beq_false a2] <;> rfl
  · rw [beq_false a3] <;> rfl

theorem repCanon_mem (r : Int) : repCanon r ∈ ([243,0,242,1] : List Int) := by
  unfold repCanon
  split
  · decide
  split
  · decide
  split
  · decide
  · decide

theorem select_canon (c : Instruction_Context) (cet : Bool) (b : BitVec 8) :
    Select_Legacy_1_Opcode_1E c true cet b =
      Select_Legacy_1_Opcode_1E {(default : Instruction_Context) with
        rep_prefix := repCanon c.rep_prefix} true cet b := by
  have e1 := repCanon_beq c.rep_prefix 243 (.inl rfl)
  have e2 := repCanon_beq c.rep_prefix 0 (.inr (.inl rfl))
  have e3 := repCanon_beq c.rep_prefix 242 (.inr (.inr rfl))
  first
  | (simp only [Select_Legacy_1_Opcode_1E,e1,e2,e3])
  | (unfold Select_Legacy_1_Opcode_1E; dsimp only; rw [e1,e2,e3])
  | (unfold Select_Legacy_1_Opcode_1E; simp only [e1,e2,e3])

def regForms : List Int := [0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def regOK (e : Except (Runtime.Error Empty) Int) : Bool :=
  match e with
  | .ok q => decide (q ∈ regForms)
  | .error _ => false

theorem regOK_all : ∀ rep ∈ ([243,0,242,1] : List Int), ∀ cet : Bool, ∀ v : Fin 256,
    (BitVec.ofFin v : BitVec 8).extractLsb' 6 2 = 3#2 →
    regOK (Select_Legacy_1_Opcode_1E {(default : Instruction_Context) with rep_prefix := rep}
      true cet (BitVec.ofFin v)) = true := by
  decide +kernel

theorem select_reg (c : Instruction_Context) (cet : Bool) (b : BitVec 8)
    (hm : b.extractLsb' 6 2 = 3#2) :
    ∃ q, Select_Legacy_1_Opcode_1E c true cet b = .ok q ∧ q ∈ regForms := by
  have h : regOK (Select_Legacy_1_Opcode_1E c true cet b) = true := by
    rw [select_canon]
    exact regOK_all _ (repCanon_mem c.rep_prefix) cet b.toFin hm
  cases hs : Select_Legacy_1_Opcode_1E c true cet b with
  | error e =>
    rw [hs] at h
    exact absurd h Bool.false_ne_true
  | ok q =>
    rw [hs] at h
    exact ⟨q,rfl,of_decide_eq_true h⟩

variable [inst : Bindings] {t : BusCpu} {a : Addr} {c : Instruction_Context}

theorem endbrOff (hc : Prelude.ReportsCPUFeature Bindings.processor t CPUID_CET_SS_Encoding false) :
    (Instructions.ENDBR64 a c).run t = (.error Prefix.ud,t) := by
  unfold Instructions.ENDBR64
  spec_bind_with (cpuidCETSS_run_any hc)
  rfl

theorem endbrOn (hc : Prelude.ReportsCPUFeature Bindings.processor t CPUID_CET_SS_Encoding true)
    (cpl : t.CPL = 3) (cr4 : t.CR4 = 0x620#64) :
    (Instructions.ENDBR64 a c).run t = (Instructions.NOP_90 a c).run t := by
  cases lock : c.lock_prefix_present
  · rw [endbr64_form_of_cet t a c lock hc (by rw [cpl]; decide) (by rw [cr4]; rfl)]
    exact (nop_0F1E_form t a c lock).symm
  · unfold Instructions.ENDBR64 Instructions.NOP_90
    spec_bind_with (cpuidCETSS_run_any hc)
    rw [lock]
    rfl

end Endbr

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool}

theorem Opcode.endbrGroup (op : Opcode i s true c ip 0x1e n j keep)
    (d : DecoderState inst i s) : PathReplay i s := by
  obtain ⟨cet,hc⟩ := d.hardware.machine.env.features s CPUID_CET_SS_Encoding
  have dispatch : op.RunsForm j (Decode_Legacy_1_Opcode_1E ip c) := fun z v =>
    decodeLegacy1_run_of_opcode1E _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)
  have fail (z u : BusCpu) (e : Prefix.Error)
      (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,u)) :
      (Decode_Legacy_1_Opcode_1E ip c).run z = (.error e,u) := by
    unfold Decode_Legacy_1_Opcode_1E
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  obtain ⟨r,k,f,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | error e =>
    refine op.fetchError d k (f e rfl) ?_
    intro z v
    rw [dispatch z v,fail _ _ _ (read z v)]
  | ok b =>
    have m (z : BusCpu) (v : Prefix.Variant i s z) : In64BitMode (afterFetches z k) :=
      d.mode.after v k
    have feat (z : BusCpu) : DecoderFeatures (afterFetches z k) :=
      features d.hardware.machine.env _
    have rep (z : BusCpu) (v : Prefix.Variant i s z) :
        Prelude.ReportsCPUFeature Bindings.processor (afterFetches z k) CPUID_CET_SS_Encoding cet :=
      reportsCPUFeature_of_sameControls (v.same k) hc
    have go (form : Prefix.SM Unit)
        (eq : ∀ z, Prefix.Variant i s z →
          (Decode_Legacy_1_Opcode_1E ip c).run (afterFetches z j) = form.run (afterFetches z k)) :
        op.RunsForm k form := fun z v => by
      rw [dispatch z v,eq z v]
    have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
    by_cases hm : b.extractLsb' 6 2 = 3#2
    · obtain ⟨q,sel,mem⟩ := Endbr.select_reg c cet b hm
      have nop (eq : ∀ z, Prefix.Variant i s z → (Decode_Legacy_1_Opcode_1E ip c).run (afterFetches z j) =
            (Instructions.NOP_GPRv_GPRv_0F1E (BitVec.add ip 2#64) c).run (afterFetches z k)) :
          PathReplay i s :=
        op.nopAt d k _ next (go _ eq)
      simp only [Endbr.regForms,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · refine op.unselected k (go _ fun z v => ?_)
        unfold Decode_Legacy_1_Opcode_1E
        spec_bind_rfl
        spec_bind_with (read z v)
        spec_bind_with (m z v)
        spec_bind_with (cpuidCETSS_run_any (rep z v))
        rw [sel]
        rfl
      · have runs : op.RunsForm k (Instructions.ENDBR64 (BitVec.add ip 2#64) c) := go _ fun z v => by
          unfold Decode_Legacy_1_Opcode_1E
          decode_modrm_form_cetSS (afterFetches z j) (afterFetches z k) ip (read z v) (m z v)
            (feat z) (rep z v) sel
        have cpl (z : BusCpu) (v : Prefix.Variant i s z) : (afterFetches z k).CPL = 3 := by
          obtain ⟨_,_,_,_,rfl⟩ := v
          exact d.hardware.cpl
        have cr4 (z : BusCpu) (v : Prefix.Variant i s z) : (afterFetches z k).CR4 = 0x620#64 :=
          (v.same k).cr4.trans d.hardware.machine.cr4
        cases cet
        · refine op.locked d k fun z v => ?_
          rw [runs z v,Endbr.endbrOff (rep z v)]
        · refine op.nopAt d k _ next fun z v => ?_
          rw [runs z v,Endbr.endbrOn (rep z v) (cpl z v) (cr4 z v)]
      all_goals
        refine nop fun z v => ?_
        unfold Decode_Legacy_1_Opcode_1E
        decode_modrm_form_cetSS (afterFetches z j) (afterFetches z k) ip (read z v) (m z v)
          (feat z) (rep z v) sel
    · refine op.nopParsed d k (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm (go _ fun z v => ?_)
      exact decodeLegacy1Opcode1E_run_of_nop_memory _ _ ip c b hm (m z v) (feat z) (read z v)

end Kernel.Proofs.Direct.UserInstr
