import Kernel.Proofs.PrepNmiStack
import Kernel.Proofs.PrepRam
import Kernel.Proofs.PrepNmiFlags

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open DescriptorRead (kss ktr descriptorOffset gdtAddress gdt_low loaded)
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {early : Bool} {s : Cpu} {a v : Addr}

def afterLinear (s : Cpu) : Cpu :=
  { s with oracle := oracleSkip s.oracle 336,
           traceEventsRev := ("isa.memory", "load") :: s.traceEventsRev }

theorem Tables.afterLinear (h : Tables early s) : Tables early (PrepNmi.afterLinear s) :=
  h.transfer_eq rfl rfl

variable [inst : Bindings]

theorem core_afterLinear (hc : PrepRam.Core inst s) : PrepRam.Core inst (afterLinear s) :=
  hc.transfer_eq rfl rfl

theorem core_afterLoad (hc : PrepRam.Core inst s) : PrepRam.Core inst (dataAccess s "load") :=
  hc.transfer_eq rfl rfl

theorem core_afterReads (hc : PrepRam.Core inst s) (n : Nat) : PrepRam.Core inst (afterReads s n) := by
  induction n with
  | zero => exact hc
  | succ _ ih => exact core_afterLoad ih

theorem canonical_check (hc : PrepRam.Core inst s) (a : Addr) (size : Int)
    (can : (Is_Canonical_Wrt_Paging_Mode a size false).run s = (.ok true,s)) :
    (do if (← In_64Bit_Mode) then pure (not (← Is_Canonical_Wrt_Paging_Mode a size false))
        else pure false : Action Bool).run s = (.ok false,s) := by
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat)
    hc.machine.lma
  spec_run [In_64Bit_Mode => mode, Is_Canonical_Wrt_Paging_Mode => can]

theorem translated (hc : PrepRam.Core inst s) (h : WordAt s.external a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) (l : Address_Translation)
    (num : l.num_bytes = 8) (addr : l.linear_address = a)
    (shadow : l.is_shadow_stack_access = false) (cp : l.translation_cpl = s.CPL) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l .Memory_Read).run s = (.ok p,s) ∧
      (Physical_Mem_Read p 64).run s =
        (.ok v,{ s with traceEventsRev := ("isa.memory", "load") :: s.traceEventsRev }) := by
  subst a
  obtain ⟨p,htr,hid⟩ := hc.low_access l .Memory_Read 8 num (by decide) shadow cp low.1 low.2
  have phys := physicalMemRead_run 64 (by decide) hid s (hc.machine.env.smrr s)
    (by intro i hi; change (peek s.external _).isSome; rw [h i hi]; rfl)
  have val : BusMemory.ValueAt s.external l.linear_address v := h
  rw [val.ram (by decide)] at phys
  exact ⟨p,htr,phys⟩

theorem linear (hc : PrepRam.Core inst s) (h : WordAt s.external a v)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) :
    (Linear_Mem_Read a 64 true).run s = (.ok v,afterLinear s) := by
  let t : Cpu := { s with oracle := oracleSkip s.oracle 336 }
  have ht : PrepRam.Core inst t := hc.transfer_eq rfl rfl
  let l : Address_Translation :=
    { (linearAddressFromOracle s.oracle s.DS s.CPL a).1 with
      is_implicit_supervisor_mode_access := true }
  obtain ⟨p,htr,hphys⟩ := translated ht h low l rfl rfl rfl rfl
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

theorem Tables.gateLo (h : Tables early s) (hc : PrepRam.Core inst s) :
    (Linear_Mem_Read (gateAddress early) 64 true).run s =
      (.ok (gateWord early),PrepNmi.afterLinear s) :=
  linear hc h.installed.gateLo (by cases early <;> decide)

theorem Tables.gateHi (h : Tables early s) (hc : PrepRam.Core inst s) :
    (Linear_Mem_Read ((gateAddress early + 8) : Addr) 64 true).run s =
      (.ok (0 : Addr),PrepNmi.afterLinear s) :=
  linear hc h.installed.gateHi (by cases early <;> decide)

theorem Tables.gdt_address (h : Tables early s) (hc : PrepRam.Core inst s) (sel : Segment_Selector)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64) :
    (Calculate_And_Check_Descriptor_Linear_Address sel false false).run s =
      (.ok (gdtAddress sel),s) := by
  obtain ⟨valid,hv⟩ := Option.isSome_iff_exists.mp h.ldtr
  have read : (X86.Runtime.readInitialized s.LDTR.descriptor_valid : Action Bool).run s =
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
  spec_bind_with (show (pure s.GDTR.base : Action Addr).run s = (.ok 0x1200000,s)
    from by rw [h.gdtr]; rfl)
  spec_bind_with (liftM_run_of_ok add s)
  spec_bind_with (liftM_run_of_ok zero s)
  spec_bind_with (zeroExtend_full_run s _)
  spec_bind_with (liftM_run_of_ok global s)
  spec_bind_with (get_run s)
  spec_bind_with (show (pure (X86.Runtime.Unsigned s.GDTR.limit) : Action Int).run s =
    (.ok 63,s) from by rw [h.gdtr]; rfl)
  have allowed : ¬ ((descriptorOffset sel : Int) + 0 + 8 - 1 > 63) := by omega
  simp only [descriptorOffset,X86.Runtime.Unsigned] at allowed ⊢
  simp only [Bool.false_eq_true,↓reduceIte,allowed,decide_false]
  spec_bind_with (canonical_check hc _ 0 can)
  rfl

theorem Tables.load (h : Tables early s) (hc : PrepRam.Core inst s) (sel : Segment_Selector) (seg : Segment)
    (nonnull : Is_Null_Segment_Selector sel = .ok false)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64)
    (word : WordAt s.external (gdtAddress sel) v) :
    (Load_Segment_Descriptor sel seg false).run s =
      (.ok (DescriptorRead.loaded seg sel v),PrepNmi.afterLinear s) := by
  unfold Load_Segment_Descriptor
  spec_bind_with (liftM_run_of_ok nonnull s)
  spec_bind_with (h.gdt_address hc sel global within)
  spec_bind_with (linear hc word (gdt_low sel within))
  rfl

theorem Tables.cs (h : Tables early s) (hc : PrepRam.Core inst s) :
    (Load_Segment_Descriptor 8 s.CS false).run s =
      (.ok kcs,PrepNmi.afterLinear s) := by
  rw [hc.cs]
  exact h.load hc 8 kcs rfl rfl (by decide) h.installed.cs

theorem Tables.ss (h : Tables early s) (hc : PrepRam.Core inst s) (ss : s.SS = kss) :
    (Load_Segment_Descriptor 0x10 s.SS false).run s =
      (.ok kss,PrepNmi.afterLinear s) := by
  rw [ss]
  exact h.load hc 0x10 kss rfl rfl (by decide) h.installed.ss

theorem tr_address (hc : PrepRam.Core inst s) (off : Addr) :
    (Compute_Linear_Address ktr off s.CS).run s = (.ok (0x1202000#64 + off),s) := by
  unfold Compute_Linear_Address
  rw [specM_bind_run _ _ ((show FlatCode64 s.CS from hc.cs ▸ kcs_flat).is64Bit s
    hc.machine.lma)]
  rfl

theorem tr_translation (hc : PrepRam.Core inst s) (l : Address_Translation) (off : Addr)
    (addr : 0x1202000#64 + off = a) (hi : a.toNat + 8 ≤ 2^30) :
    (Translate_Logical_To_Linear { l with segment := ktr, offset := off, num_bytes := 8 }
        .Normal_Alignment s.CS false).run s =
      (.ok { l with
             segment := ktr, offset := off, num_bytes := 8,
             linear_address := a, is_implicit_supervisor_mode_access := true },s) := by
  subst a
  have mode := (show FlatCode64 s.CS from hc.cs ▸ kcs_flat).is64Bit s hc.machine.lma
  have can : (Is_Canonical_Wrt_Paging_Mode (0x1202000#64 + off) 64 false).run s =
      (.ok true,s) :=
    hc.machine.canonical_low _ 8 (by decide) (by omega) false
  have system : Is_System_Segment ktr = .ok true := rfl
  have nonnull : Is_Null_Segment_Selector ktr.selector = .ok false := rfl
  have code : (X86.Runtime.readInitialized ktr.is_code : Action Bool).run s =
      (.ok false,s) := rfl
  unfold Translate_Logical_To_Linear
  spec_run [Compute_Linear_Address => tr_address hc off,
    Is_System_Segment => system, Is_Null_Segment_Selector => nonnull,
    X86.Runtime.readInitialized => code,
    Is_Alignment_Checking_Enabled => hc.machine.align,
    Is_64Bit_Code_Segment => mode,
    Is_Canonical_Wrt_Paging_Mode => can, Check_LASS_Violation => hc.machine.lass _]

theorem tr_word (hc : PrepRam.Core inst s) (off : Addr) (addr : 0x1202000#64 + off = a)
    (h : WordAt s.external a v) (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) :
    (Logical_Mem_Read ktr off 64 .Memory_Read .Normal_Alignment false).run s =
      (.ok v,dataAccess s "load") := by
  let t : Cpu := { s with oracle := oracleSkip s.oracle 464 }
  have ht : PrepRam.Core inst t := hc.transfer_eq rfl rfl
  let l := (logicalAddressFromOracle s.oracle ktr s.CPL off).1
  have hlin := tr_translation ht l off addr low.2
  obtain ⟨p,htr,hphys⟩ := translated ht h low
    { l with num_bytes := 8, linear_address := a, is_implicit_supervisor_mode_access := true }
    rfl rfl rfl rfl
  have mode := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat)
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

theorem Tables.ist2 (h : Tables false s) (hc : PrepRam.Core inst s) :
    (Logical_Mem_Read s.TR 0x2c 64 .Memory_Read .Normal_Alignment false).run s =
      (.ok (0x1209000 : Addr),dataAccess s "load") := by
  rw [h.tr rfl]
  exact tr_word hc 0x2c rfl (h.installed.ist2 rfl) (by decide)

theorem stackReady (hc : PrepRam.Core inst s) (early : Bool) :
    StackReady early s := by
  refine ⟨hc,hc.cs,hc.stack,hc.machine.env,?_,?_⟩
  · intro t i n v hi hw h
    have low := slot_low early hi
    exact ⟨show (slot early i).toNat + n / 8 ≤ 2^30 by omega,
      ⟨by omega,.inr low.1⟩,h.present⟩
  · intro t i hi hb
    have low := slot_low early hi
    have bound := slot_in early hi
    have lim := top_bounds early
    refine ⟨low.2,⟨⟨by omega,.inr low.1⟩,?_⟩,?_⟩
    · intro j hj
      apply hb
      unfold Scratch
      rw [addr_sum _ _ (by omega)]
      omega
    · change Apart BootPT.used (slot early i) 8
      refine ⟨by omega,?_⟩
      intro p hp
      have ha := hp.area
      unfold BootPT.area at ha
      omega

end Kernel.Proofs.Direct.PrepNmi
