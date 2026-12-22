import Kernel.Proofs.RunNmiAccess
import Kernel.Proofs.DescriptorReadGdt

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees DescriptorRead
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [inst : Bindings] {s : BusCpu} {a v : Addr}

theorem access_afterLinear (hc : Access inst s) : Access inst (afterLinear s) :=
  hc.same rfl rfl

theorem canonical_check (hc : Access inst s) (a : Addr) (size : Int)
    (can : (Is_Canonical_Wrt_Paging_Mode a size false).run s = (.ok true,s)) :
    (do if (← In_64Bit_Mode) then pure (not (← Is_Canonical_Wrt_Paging_Mode a size false))
        else pure false : Walk.Action Bool).run s = (.ok false,s) := by
  have mode := in64BitMode_of_flatCode64 hc.flat
    hc.machine.lma
  spec_run [In_64Bit_Mode => mode, Is_Canonical_Wrt_Paging_Mode => can]

theorem translated (hc : Access inst s) (h : WordAt s.external.ram a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) (l : Address_Translation)
    (num : l.num_bytes = 8) (addr : l.linear_address = a)
    (shadow : l.is_shadow_stack_access = false) (cp : l.translation_cpl = s.CPL)
    (hs : l.is_implicit_supervisor_mode_access = true) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l .Memory_Read).run s = (.ok p,s) ∧
      (Physical_Mem_Read p 64).run s =
        (.ok v,{ s with traceEventsRev := ("isa.memory", "load") :: s.traceEventsRev }) := by
  subst a
  obtain ⟨p,htr,hid⟩ := hc.physical l .Memory_Read 8 num (by decide)
    (by rw [cp]; exact hc.cpl) (Walk.Supervisor.implicitAccess hs shadow) low.1 low.2
  have phys := physicalMemRead_run 64 (by decide) hid s (hc.machine.env.smrr s)
    (by intro i hi; rw [bus_present,h i hi]; rfl)
  rw [h.load low.2] at phys
  exact ⟨p,htr,phys⟩

theorem linear (hc : Access inst s) (h : WordAt s.external.ram a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) :
    (Linear_Mem_Read a 64 true).run s = (.ok v,afterLinear s) := by
  let t : BusCpu := { s with oracle := oracleSkip s.oracle 336 }
  have ht : Access inst t := hc.same rfl rfl
  let l : Address_Translation :=
    { (linearAddressFromOracle s.oracle s.DS s.CPL a).1 with
      is_implicit_supervisor_mode_access := true }
  obtain ⟨p,htr,hphys⟩ := translated ht h low l rfl rfl rfl rfl rfl
  have can : (Is_Canonical_Wrt_Paging_Mode a 64 false).run s = (.ok true,s) :=
    hc.machine.canonical_low a 8 (by decide) (by omega) false
  unfold Linear_Mem_Read
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (canonical_check hc a 64 can)
  spec_run [Create_Linear_Address => createLinearAddress64_run s a hc.machine.lma,
    Check_LASS_Violation => ht.machine.lass l,
    Check_Data_Read_Breakpoint => checkDataReadBreakpoint_run t _ _ ⟨ht.debug⟩,
    Translate_Linear_To_Physical.interpreted => htr,
    Physical_Mem_Read => hphys]

theorem gdt_address (h : Tables s) (hc : Access inst s) (sel : Segment_Selector)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64) :
    (Calculate_And_Check_Descriptor_Linear_Address sel false false).run s =
      (.ok (gdtAddress sel),s) := by
  obtain ⟨valid,hv⟩ := Option.isSome_iff_exists.mp h.ldtr
  have read : (X86.Runtime.readInitialized s.LDTR.descriptor_valid : Walk.Action Bool).run s =
      (.ok valid,s) := by rw [hv]; rfl
  have add : Std.Bits.Add_int (n := 64) 0x1200000 (descriptorOffset sel) =
      .ok (gdtAddress sel) := by
    rw [stdAddInt_eq_ok _ _ (by decide), BitVec.ofInt_natCast]
    rfl
  have zero : Std.Bits.Add_int (n := 64) (gdtAddress sel) 0 = .ok (gdtAddress sel) := by
    rw [stdAddInt_eq_ok _ _ (by decide)]
    exact congrArg Except.ok (BitVec.add_zero _)
  have low := gdt_low sel within
  have can := (isCanonicalWrtPagingMode_zero_run s (gdtAddress sel) false).trans
    (hc.machine.canonical_low _ 1 (by decide) (by omega) false)
  unfold Calculate_And_Check_Descriptor_Linear_Address
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with read
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with (show (pure s.GDTR.base : Walk.Action Addr).run s = (.ok 0x1200000,s)
    from by rw [h.gdtr]; rfl)
  spec_bind_with (liftM_run_of_ok add s)
  spec_bind_with (liftM_run_of_ok zero s)
  spec_bind_with (zeroExtend_full_run s _)
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with (show (pure (X86.Runtime.Unsigned s.GDTR.limit) : Walk.Action Int).run s =
    (.ok 63,s) from by rw [h.gdtr]; rfl)
  have allowed : ¬ ((descriptorOffset sel : Int) + 0 + 8 - 1 > 63) := by omega
  simp only [descriptorOffset,X86.Runtime.Unsigned] at allowed ⊢
  simp only [Bool.false_eq_true,↓reduceIte,allowed,decide_false]
  spec_bind_with (canonical_check hc _ 0 can)
  rfl

theorem load (h : Tables s) (hc : Access inst s) (sel : Segment_Selector) (seg : Segment)
    (nonnull : Is_Null_Segment_Selector sel = .ok false)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64)
    (word : WordAt s.external.ram (gdtAddress sel) v) :
    (Load_Segment_Descriptor sel seg false).run s =
      (.ok (DescriptorRead.loaded seg sel v),DescriptorRead.afterLinear s) := by
  unfold Load_Segment_Descriptor
  spec_bind_with (liftM_run_of_ok nonnull s)
  spec_bind_with (gdt_address h hc sel global within)
  spec_bind_with (linear hc word (gdt_low sel within))
  rfl

theorem tr_address (hc : Access inst s) (off : Addr) :
    (Compute_Linear_Address ktr off s.CS).run s = (.ok (0x1202000#64 + off),s) := by
  unfold Compute_Linear_Address
  rw [specM_bind_run _ _ (hc.flat.is64Bit s
    hc.machine.lma)]
  rfl

theorem tr_translation (hc : Access inst s) (l : Address_Translation) (off : Addr)
    (addr : 0x1202000#64 + off = a) (hi : a.toNat + 8 ≤ 2^30) :
    (Translate_Logical_To_Linear { l with segment := ktr, offset := off, num_bytes := 8 }
        .Normal_Alignment s.CS false).run s =
      (.ok { l with
             segment := ktr, offset := off, num_bytes := 8,
             linear_address := a, is_implicit_supervisor_mode_access := true },s) := by
  subst a
  have mode := hc.flat.is64Bit s hc.machine.lma
  have can : (Is_Canonical_Wrt_Paging_Mode (0x1202000#64 + off) 64 false).run s =
      (.ok true,s) :=
    hc.machine.canonical_low _ 8 (by decide) (by omega) false
  have system : Is_System_Segment ktr = .ok true := rfl
  have nonnull : Is_Null_Segment_Selector ktr.selector = .ok false := rfl
  have code : (X86.Runtime.readInitialized ktr.is_code : Walk.Action Bool).run s =
      (.ok false,s) := rfl
  unfold Translate_Logical_To_Linear
  spec_run [Compute_Linear_Address => tr_address hc off,
    Is_System_Segment => system, Is_Null_Segment_Selector => nonnull,
    X86.Runtime.readInitialized => code,
    Is_Alignment_Checking_Enabled => hc.machine.align,
    Is_64Bit_Code_Segment => mode,
    Is_Canonical_Wrt_Paging_Mode => can, Check_LASS_Violation => hc.machine.lass _]

theorem tr_word (hc : Access inst s) (off : Addr) (addr : 0x1202000#64 + off = a)
    (h : WordAt s.external.ram a v) (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) :
    (Logical_Mem_Read ktr off 64 .Memory_Read .Normal_Alignment false).run s =
      (.ok v,dataAccess s "load") := by
  let t : BusCpu := { s with oracle := oracleSkip s.oracle 464 }
  have ht : Access inst t := hc.same rfl rfl
  let l := (logicalAddressFromOracle s.oracle ktr s.CPL off).1
  have hlin := tr_translation ht l off addr low.2
  obtain ⟨p,htr,hphys⟩ := translated ht h low
    { l with num_bytes := 8, linear_address := a, is_implicit_supervisor_mode_access := true }
    rfl rfl rfl rfl rfl
  have mode := in64BitMode_of_flatCode64 hc.flat
    hc.machine.lma
  unfold Logical_Mem_Read
  rw [accelerated_eq_self]
  unfold Logical_Mem_Read.source
  simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
  spec_bind_with (checkReadPermission_run_of_mode s ktr mode)
  spec_bind_with (createLogicalAddress_run s ktr off 64 (by decide))
  spec_bind_with (get_run t)
  spec_bind_with hlin
  spec_bind_rfl
  spec_bind_with (checkDataReadBreakpoint_run t _ _ ⟨ht.debug⟩)
  spec_bind_with htr
  exact hphys

theorem ist2 (h : Tables s) (hc : Access inst s) :
    (Logical_Mem_Read s.TR 0x2c 64 .Memory_Read .Normal_Alignment false).run s =
      (.ok (0x1209000 : Addr),dataAccess s "load") := by
  rw [h.tr]
  exact tr_word hc 0x2c rfl h.installed.ist2 (by decide)

end Kernel.Proofs.Direct.RunNmi
