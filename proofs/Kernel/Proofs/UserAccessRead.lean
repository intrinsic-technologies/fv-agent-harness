import Kernel.Proofs.UserAccessLock

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option pp.maxSteps 440

variable {n : Nat} {s : BusCpu} {i : Fin 16} {seg : Segment} {off a : Addr}
  {kind : Memory_Access_Type} {lock : Bool} {p : Address_Translation} {m : Ram}

noncomputable def readTail [Bindings] (n : Nat) (lock : Bool) (p : Address_Translation) :
    Walk.Action (BitVec n) := do
  if lock then
    Check_UC_Lock p.translation1.memory_type
    Check_Split_Lock p.translation1.physical_address n
    Check_Bus_Lock_Trap p.translation1.physical_address n p.translation1.memory_type
    if !(← Is_Aligned (n := 64) p.translation1.physical_address (← Std.Integer.Positive_Divide n 8)) then
      Unimplemented_Feature "LockedMemRead" true false
    Unimplemented_Feature "Logical_Mem_Read(acquire_lock=>True)" true false
  let value ← Physical_Mem_Read p n
  return value

variable [inst : Bindings]

theorem readStart (h : UserState.Hardware inst i s) (w : Width n) (seg : Segment)
    (off : Addr) (align : Memory_Alignment_Type)
    (valid : kind = .Memory_Read ∨ kind = .Memory_Read_Modify_Write)
    (rmw : lock = true → kind = .Memory_Read_Modify_Write) :
    (Logical_Mem_Read seg off n kind align lock).run s =
      (request seg off n align kind false (readTail n lock)).run s := by
  have mode := in64BitMode_of_flatCode64 h.flat h.machine.lma
  have nonneg : decide (0 ≤ (n : Int)) = true := by simp
  unfold Logical_Mem_Read
  rw [accelerated_eq_self]
  unfold Logical_Mem_Read.source
  rw [w.valid]
  rcases valid with rfl|rfl
  · have clear : lock = false := by cases lock <;> simp_all
    subst lock
    simp (config := {decide := true}) only [nonneg,assert_of_true,↓reduceIte,pure_bind]
    rw [specM_bind_run _ _ (checkReadPermission_run_of_mode s seg mode)]
    rfl
  · simp (config := {decide := true}) only [nonneg,assert_of_true,↓reduceIte,pure_bind]
    rw [specM_bind_run _ _ (checkReadPermission_run_of_mode s seg mode),
        specM_bind_run _ _ (checkWritePermission_run_of_mode s seg mode)]
    cases lock <;> rfl

theorem readBlocked (s : BusCpu) (wb : p.translation1.memory_type = .Memory_Type_Write_Back)
    {splitFlag : Bool} (hs : Is_Cache_Split_Access p.translation1.physical_address n = .ok splitFlag)
    (deny : blocked s splitFlag = true) :
    (readTail n true p).run s = (.error ac,s) := by
  have split := splitLock s hs
  rw [ite_eq_left deny] at split
  unfold readTail
  simp only [↓reduceIte,wb]
  spec_bind_with (checkUCLock_run_wb s)
  exact specM_bind_run_error _ _ split

theorem readLocked (hw : Attempt inst m i s) (backed : UserRun.SlotBacked m i)
    (cpl : s.CPL = 3) (span : Span i p (n/8)) (wb : p.translation1.memory_type = .Memory_Type_Write_Back)
    (w : Width n) {splitFlag enabled : Bool}
    (hs : Is_Cache_Split_Access p.translation1.physical_address n = .ok splitFlag)
    (allow : blocked s splitFlag = false)
    (cp : Prelude.ReportsCPUFeature inst.processor s CPUID_BUS_LOCK_DETECT_Encoding enabled) :
    (readTail n true p).run s =
      (.ok (load m p n),{mark s (trap s enabled splitFlag) with
        traceEventsRev := ("isa.memory","load") :: (mark s (trap s enabled splitFlag)).traceEventsRev}) := by
  let t := mark s (trap s enabled splitFlag)
  have split := splitLock s hs
  rw [allow,ite_eq_right (by decide : ¬ false = true)] at split
  have phys := span.read w.bounds.2.2 backed (hw.marked (trap s enabled splitFlag))
  have pos : (0 : Int) < (↑(n/8 : Nat) : Int) := by have := w.bounds; omega
  unfold readTail
  simp only [↓reduceIte,wb]
  spec_bind_with (checkUCLock_run_wb s)
  spec_bind_with split
  spec_bind_with (busTrap s cpl hs cp)
  spec_bind_with (divide n t)
  spec_bind_with (liftM_run_of_ok (isAligned_eq p.translation1.physical_address pos) t)
  split <;>
    spec_run [Unimplemented_Feature => unimplementedFeature_lock_run t _ (by simp),
      Physical_Mem_Read => phys]

theorem readGeneral (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (hs : SegmentOK seg off a)
    (w : Width n) (align : Memory_Alignment_Type) (kind : Memory_Access_Type)
    (valid : kind = .Memory_Read ∨ kind = .Memory_Read_Modify_Write)
    (lock : Bool) (rmw : lock = true → kind = .Memory_Read_Modify_Write) :
    (∃ e, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Logical_Mem_Read seg off n kind align lock).run z = (.error e,afterFetches z 1)) ∨
    (∃ (v : BitVec n) (flag : Bool), ((lock = true → s.IA32_DEBUGCTL.extractLsb' 2 1 = 0) →
      flag = false) ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Logical_Mem_Read seg off n kind align lock).run z = (.ok v,mark (dataAccess z "load") flag)) := by
  rcases prepare h holes backed hs w align kind false (readTail n lock)
    with ⟨e,err,fail⟩ | ⟨p,span,wb,run⟩
  · exact .inl ⟨e,err,fun z hz =>
      (readStart (variantHardware h hz) w seg off align valid rmw).trans (fail z hz)⟩
  cases lock
  · refine .inr ⟨load s.external.ram p n,false,fun _ => rfl,?_⟩
    intro z v
    rw [readStart (variantHardware h v) w seg off align valid rmw,run z v]
    exact span.read w.bounds.2.2 backed (variantAttempt h v 1)
  obtain ⟨splitFlag,split⟩ := cacheSplit h.machine.env w p.translation1.physical_address
  by_cases denied : blocked s splitFlag = true
  · refine .inl ⟨ac,acFault,?_⟩
    intro z v
    rw [readStart (variantHardware h v) w seg off align valid rmw,run z v]
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact readBlocked _ wb split denied
  obtain ⟨enabled,cp⟩ := h.machine.env.features s CPUID_BUS_LOCK_DETECT_Encoding
  refine .inr ⟨load s.external.ram p n,trap s enabled splitFlag,
    fun clear => trap_clear s enabled splitFlag (clear rfl),?_⟩
  intro z v
  rw [readStart (variantHardware h v) w seg off align valid rmw,run z v]
  have hw := variantAttempt h v 1
  have fixed : fixedPart (afterFetches z 1) = fixedPart s := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have cp' := reportsCPUFeature_of_sameControls (SameControls.of_fixedPart fixed) cp
  have allow : blocked (afterFetches z 1) splitFlag = false := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact Bool.eq_false_iff.mpr denied
  have endRead := readLocked hw backed (variantHardware h v).cpl span wb w split allow cp'
  refine endRead.trans ?_
  have et : trap (afterFetches z 1) enabled splitFlag = trap s enabled splitFlag := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  rw [et]
  cases trap s enabled splitFlag <;> rfl

theorem read (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (hs : SegmentOK seg off a)
    (w : Width n) (align : Memory_Alignment_Type) (kind : Memory_Access_Type)
    (valid : kind = .Memory_Read ∨ kind = .Memory_Read_Modify_Write)
    (lock : Bool) (rmw : lock = true → kind = .Memory_Read_Modify_Write)
    (clear : lock = true → s.IA32_DEBUGCTL.extractLsb' 2 1 = 0) :
    (∃ e, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Logical_Mem_Read seg off n kind align lock).run z = (.error e,afterFetches z 1)) ∨
    (∃ v : BitVec n, ∀ z, UserInstr.Prefix.Variant i s z →
      (Logical_Mem_Read seg off n kind align lock).run z = (.ok v,dataAccess z "load")) := by
  rcases readGeneral h holes backed hs w align kind valid lock rmw with err | ⟨v,flag,off,run⟩
  · exact .inl err
  · have := off clear
    subst flag
    exact .inr ⟨v,run⟩

end Kernel.Proofs.Direct.UserAccess
