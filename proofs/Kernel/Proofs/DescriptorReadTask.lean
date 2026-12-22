import Kernel.Proofs.DescriptorReadLinear

namespace Kernel.Proofs.Direct.DescriptorRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [inst : Bindings] {s : BusCpu} {a v : Addr}

theorem tr_address (hc : EntryCore inst s) (off : Addr) :
    (Compute_Linear_Address ktr off s.CS).run s = (.ok (0x1202000#64 + off),s) := by
  unfold Compute_Linear_Address
  rw [specM_bind_run _ _ ((show FlatCode64 s.CS from hc.cs ▸ kcs_flat).is64Bit s
    hc.machine.lma)]
  rfl

theorem tr_translation (hc : EntryCore inst s) (l : Address_Translation) (off : Addr)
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
  have code : (X86.Runtime.readInitialized ktr.is_code : Walk.Action Bool).run s =
      (.ok false,s) := rfl
  unfold Translate_Logical_To_Linear
  spec_run [Compute_Linear_Address => tr_address hc off,
    Is_System_Segment => system, Is_Null_Segment_Selector => nonnull,
    X86.Runtime.readInitialized => code,
    Is_Alignment_Checking_Enabled => hc.machine.align,
    Is_64Bit_Code_Segment => mode,
    Is_Canonical_Wrt_Paging_Mode => can, Check_LASS_Violation => hc.machine.lass _]

theorem tr_word (hc : EntryCore inst s) (off : Addr) (addr : 0x1202000#64 + off = a)
    (h : WordAt s.external.ram a v) (low : 0x100000 ≤ a.toNat ∧ a.toNat + 8 ≤ 2^30) :
    (Logical_Mem_Read ktr off 64 .Memory_Read .Normal_Alignment false).run s =
      (.ok v,dataAccess s "load") := by
  let t : BusCpu := { s with oracle := oracleSkip s.oracle 464 }
  have ht : EntryCore inst t := hc.transfer_eq rfl rfl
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

theorem Tables.ist2 (h : Tables s) (hc : EntryCore inst s) :
    (Logical_Mem_Read s.TR 0x2c 64 .Memory_Read .Normal_Alignment false).run s =
      (.ok (0x1209000 : Addr),dataAccess s "load") := by
  rw [h.tr]
  exact tr_word hc 0x2c rfl h.installed.ist2 (by decide)

end Kernel.Proofs.Direct.DescriptorRead
