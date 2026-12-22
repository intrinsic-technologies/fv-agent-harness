import Kernel.Proofs.ColdGuardFillSimdSelect
import Kernel.Proofs.ColdGuardFillSimdRegisters
import Kernel.Proofs.FxStateUserInstrOut

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Fx (Action Sets Uniform)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

def reserved (wrong first second : Bool) (c : Instruction_Context) : Action Unit := do
  if wrong and ((← In_64Bit_Mode) and first and c.rep_prefix == 0) then
    liftM Report_Invalid_Opcode
  if wrong and ((← In_64Bit_Mode) and second and c.rep_prefix == 0) then
    liftM Report_Invalid_Opcode
  if wrong and ((← In_64Bit_Mode) and (c.rep_prefix == 242 or c.rep_prefix == 243)) then
    liftM Report_Invalid_Opcode
  Unimplemented_Feature "unselected instruction form" false true

theorem reserved_sets (wrong first second : Bool) (c : Instruction_Context) (ip : Addr) :
    Sets ip (reserved wrong first second c) := by
  have mode : Uniform In_64Bit_Mode := by
    intro s hs
    exact ⟨_,_,.done true (.refl s),fun _ => hs.mode.of_cs_lma_eq rfl rfl⟩
  unfold reserved
  iterate 3
    refine mode.thenSets (fun _ => ?_)
    apply reject
  intro s _
  exact ⟨s.Next_IP,_,_,.failed (.gap "unimplemented feature: unselected instruction form"
    (by decide +kernel)) (.refl s),fun _ h => by contradiction,fun _ => rfl⟩

structure Pair where
  mm : Addr → Instruction_Context → BitVec 3 → BitVec 3 → Action Unit
  xx : Addr → Instruction_Context → BitVec 2 → BitVec 3 → BitVec 3 → Action Unit

def Pair.missing (mask : Bool) :=
  if mask then "disabled decoder capability: CPUID_MMX"
  else "disabled decoder capability: CPUID_SSE"

theorem pair_index (mm : Bool) (c : Instruction_Context) (b : BitVec 8) :
    Select_Legacy_1_Opcode_D7 c true mm true b = .ok
      (if b.extractLsb' 6 2 = 3 then if c.osz_prefix_present then 2 else if mm then 1 else -1
       else 0) := by
  simp only [Select_Legacy_1_Opcode_D7,sliceInclusive_eq,bitSlice_get_bitVec,
    Int.reduceToNat,Int.reduceSub,Int.reduceAdd]
  have choose : ∀ (m : BitVec 2) (p : Bool),
      (if (m == 3 and (true and !p)) = true then if (!mm) = true then pure (-1) else pure 1
       else if (m == 3 and (true and p)) = true then if (!true) = true then pure (-2) else pure 2
       else pure 0) = (Except.ok (if m = 3 then if p then 2 else if mm then 1 else -1
         else 0) : Except (Runtime.Error Empty) Int) := by
    intro m p
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
    rcases h with rfl|rfl|rfl|rfl <;> cases p <;> cases mm <;> rfl
  exact choose (b.extractLsb' 6 2) c.osz_prefix_present

def Pair.action (f : Pair) (mask mm : Bool) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) : Action Unit :=
  let md := b.extractLsb' 6 2
  let reg := b.extractLsb' 3 3
  let rm := b.extractLsb' 0 3
  let next := BitVec.add ip 2#64
  if md = 3 then
    if c.osz_prefix_present then f.xx next c 3 reg rm
    else if mm then f.mm next c reg rm else Unimplemented_Feature (Pair.missing mask) false true
  else reserved (md != 3) (!c.osz_prefix_present) c.osz_prefix_present c

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr}
  {c : Instruction_Context} {x : BitVec 8} {n j k : Nat} {keep : Bool}

def feature (mask : Bool) : Action Bool :=
  if mask then CPUID_MMX else CPUID_SSE

def Pair.select (f : Pair) (mask : Bool) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) : Action Unit := do
  let md := b[7:6]
  let reg := b[5:3]
  let rm := b[2:0]
  let choice ← Select_Legacy_1_Opcode_D7 c (← In_64Bit_Mode) (← feature mask) (← CPUID_SSE2) b
  if choice == 1 then
    f.mm (← Std.Bits.Add_int (n := 64) ip 2) c reg rm
    return ()
  if choice == -1 then
    Unimplemented_Feature (Pair.missing mask) false true
    return ()
  if choice == 2 then
    f.xx (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -2 then
    Unimplemented_Feature "disabled decoder capability: CPUID_SSE2" false true
    return ()
  reserved (md != 3) (!c.osz_prefix_present) c.osz_prefix_present c

theorem Pair.select_run (f : Pair) (mask mm : Bool) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (mode : In64BitMode s) (hm : (feature mask).run s = (.ok mm,s))
    (hs : Prelude.ReportsCPUFeature inst.processor s CPUID_SSE2_Encoding true) :
    (f.select mask ip c b).run s = (f.action mask mm ip c b).run s := by
  have h2 : CPUID_SSE2.run s = (.ok true,s) := readCPUIDFeature_run hs
  unfold Pair.select
  spec_bind_with mode
  spec_bind_with hm
  spec_bind_with h2
  rw [pair_index]
  unfold Pair.action
  by_cases h : b.extractLsb' 6 2 = 3
  · cases c.osz_prefix_present
    · cases mm
      · simp only [h,Bool.false_eq_true,↓reduceIte]
        spec_bind_rfl
        exact specM_bind_pure_unit_run _ _
      · simp only [h,Bool.false_eq_true,↓reduceIte]
        spec_bind_rfl
        spec_bind_rfl
        exact specM_bind_pure_unit_run _ _
    · simp only [sliceInclusive_eq,bitSlice_get_bitVec,Int.reduceToNat,Int.reduceSub,Int.reduceAdd,
        h,↓reduceIte]
      spec_bind_rfl
      spec_bind_rfl
      exact specM_bind_pure_unit_run _ _
  · simp only [h,↓reduceIte]
    spec_bind_rfl
    rfl

theorem Pair.selected (f : Pair) (mask : Bool) (dispatch : Dispatch x (getMod (f.select mask)))
    (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ k reg rm,
      SelectedRun i s ip c n k (f.mm (BitVec.add ip 2#64) c reg rm) ∨
      SelectedRun i s ip c n k (f.xx (BitVec.add ip 2#64) c 3 reg rm) := by
  rcases Dispatch.fetch (f.select mask) dispatch op d with done | ⟨b,k,run⟩
  · exact .inl done
  have available : ∃ mm, (mm = false → mask = true) ∧ ∀ z, Prefix.Variant i s z →
      (feature mask).run (afterFetches z k) = (.ok mm,afterFetches z k) := by
    cases mask
    · exact ⟨true,fun h => by contradiction,fun _ _ =>
        readCPUIDFeature_run (Fx.sse d.hardware.machine.env _)⟩
    · obtain ⟨mm,report⟩ := Fx.mmx d k
      exact ⟨mm,fun _ => rfl,fun z v => readCPUIDFeature_run (report z v)⟩
  obtain ⟨mm,whenDisabled,hmm⟩ := available
  have eq : SelectedRun i s ip c n k (f.action mask mm ip c b) := by
    intro z v
    rw [run z v,f.select_run mask mm ip c b (d.mode.after v k) (hmm z v)
      (Fx.sse2 d.hardware.machine.env _)]
  unfold Pair.action at eq
  dsimp only at eq
  split at eq
  · split at eq
    · exact .inr ⟨k,_,_,.inr eq⟩
    · split at eq
      · exact .inr ⟨k,_,_,.inl eq⟩
      · rename_i h
        rw [whenDisabled (Bool.eq_false_iff.mpr h)] at eq
        exact .inl (Fx.mmxDisabled op k eq)
  · exact .inl ((reserved_sets _ _ _ c _).replay op d
      (Canonical.next (op.low d) (k := 2) (by decide)) k eq)

end Kernel.Proofs.Direct.UserInstr.Packed
