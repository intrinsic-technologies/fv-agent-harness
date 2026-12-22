import Kernel.Proofs.ColdGuardFillSimdMode
import Kernel.Proofs.ColdGuardFillSimdFeatures
import Kernel.Proofs.PrepPciSimdFeatures

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Fx (Action)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

theorem select_index (both mm : Bool) (c : Instruction_Context) (b : BitVec 8) :
    selector both c true mm true b = .ok
      (if c.osz_prefix_present then if b.extractLsb' 6 2 = 3 then 4 else 3
       else if mm then if b.extractLsb' 6 2 = 3 then 2 else 1
       else if b.extractLsb' 6 2 = 3 then -2 else -1) := by
  have eq : selector both c true mm true b = Select_Legacy_1_Opcode_D1 c true mm true b := by
    cases both <;> rfl
  rw [eq]
  simp only [Select_Legacy_1_Opcode_D1,sliceInclusive_eq,bitSlice_get_bitVec,
    Int.reduceToNat,Int.reduceSub,Int.reduceAdd]
  have choose : ∀ (m : BitVec 2) (p : Bool),
      (if (m != 3 and (true and !p)) = true then if (!mm) = true then pure (-1) else pure 1
       else if (m == 3 and (true and !p)) = true then if (!mm) = true then pure (-2) else pure 2
       else if (m != 3 and (true and p)) = true then if (!true) = true then pure (-3) else pure 3
       else if (m == 3 and (true and p)) = true then if (!true) = true then pure (-4) else pure 4
       else pure 0) = (Except.ok (if p then if m = 3 then 4 else 3
         else if mm then if m = 3 then 2 else 1 else if m = 3 then -2 else -1) :
           Except (Runtime.Error Empty) Int) := by
    intro m p
    have casesM : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
    rcases casesM with rfl|rfl|rfl|rfl <;> cases p <;> cases mm <;> rfl
  exact choose (b.extractLsb' 6 2) c.osz_prefix_present

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr}
  {c : Instruction_Context} {x : BitVec 8} {n j k : Nat} {keep : Bool}

def Binary.action (f : Binary) (both mm : Bool) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) : Action Unit :=
  let md := b.extractLsb' 6 2
  let reg := b.extractLsb' 3 3
  let rm := b.extractLsb' 0 3
  let next := BitVec.add ip 2#64
  if c.osz_prefix_present then
    if md = 3 then f.xxReg next c md reg rm else f.xxMem next c md reg rm
  else if mm then
    if md = 3 then f.mmReg next c reg rm else f.mmMem next c md reg rm
  else Unimplemented_Feature (missing both) false true

theorem Binary.select_run (f : Binary) (both mm : Bool) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (mode : In64BitMode s)
    (hm : Prelude.ReportsCPUFeature inst.processor s CPUID_MMX_Encoding mm)
    (hs : Prelude.ReportsCPUFeature inst.processor s CPUID_SSE2_Encoding true) :
    (f.selectMode both ip c b).run s = (f.action both mm ip c b).run s := by
  have h1 : CPUID_MMX.run s = (.ok mm,s) := readCPUIDFeature_run hm
  have h2 : CPUID_SSE2.run s = (.ok true,s) := readCPUIDFeature_run hs
  unfold Binary.selectMode
  spec_bind_with mode
  spec_bind_with h1
  spec_bind_with h2
  rw [select_index]
  unfold Binary.action
  cases osz : c.osz_prefix_present
  · cases mm
    · by_cases h : b.extractLsb' 6 2 = 3
      all_goals
        simp only [h,Bool.false_eq_true,↓reduceIte]
        spec_bind_rfl
        exact specM_bind_pure_unit_run _ _
    · by_cases h : b.extractLsb' 6 2 = 3
      all_goals
        simp only [h,Bool.false_eq_true,↓reduceIte]
        spec_bind_rfl
        spec_bind_rfl
        exact specM_bind_pure_unit_run _ _
  · by_cases h : b.extractLsb' 6 2 = 3
    all_goals
      simp only [sliceInclusive_eq,bitSlice_get_bitVec,Int.reduceToNat,Int.reduceSub,Int.reduceAdd,
        h,↓reduceIte]
      spec_bind_rfl
      spec_bind_rfl
      exact specM_bind_pure_unit_run _ _

theorem Binary.selected (f : Binary) (both : Bool) (dispatch : Dispatch x (f.decodeMode both))
    (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k mm, SelectedRun i s ip c n k (f.action both mm ip c b) := by
  rcases Dispatch.fetch (f.selectMode both) dispatch op d with done | ⟨b,k,run⟩
  · exact .inl done
  obtain ⟨mm,report⟩ := Fx.mmx d k
  refine .inr ⟨b,k,mm,?_⟩
  intro z v
  rw [run z v,f.select_run both mm ip c b (d.mode.after v k) (report z v) (Fx.sse2 d.hardware.machine.env _)]

theorem disabled (both : Bool) (op : Opcode i s true c ip x n j keep)
    (run : SelectedRun i s ip c n k (Unimplemented_Feature (missing both) false true)) :
    PathReplay i s := by
  cases both
  · exact Fx.mmxDisabled op k run
  · refine FullReplay.path (.gap
      (msg := "unimplemented feature: disabled decoder capability: CPUID_SSE2 and CPUID_MMX")
      (by decide +kernel) k ?_)
    exact fun z v => op.error v (run z v)

end Kernel.Proofs.Direct.UserInstr.Packed
